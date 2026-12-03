import Zstd.Code.lib.compress.«zstd_lazy.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_lazy.c`: bodies that call functions

`ZSTD_BtFindBestMatch_dedicatedDictSearch_4`, `ZSTD_BtFindBestMatch_dedicatedDictSearch_5`,
`ZSTD_BtFindBestMatch_dedicatedDictSearch_6`, `ZSTD_BtFindBestMatch_dictMatchState_4`,
`ZSTD_BtFindBestMatch_dictMatchState_5`, `ZSTD_BtFindBestMatch_dictMatchState_6`,
`ZSTD_BtFindBestMatch_extDict_4`, `ZSTD_BtFindBestMatch_extDict_5`,
`ZSTD_BtFindBestMatch_extDict_6`, `ZSTD_BtFindBestMatch_noDict_4`,
`ZSTD_BtFindBestMatch_noDict_5`, `ZSTD_BtFindBestMatch_noDict_6`,
`ZSTD_HcFindBestMatch_dedicatedDictSearch_4`, `ZSTD_HcFindBestMatch_dedicatedDictSearch_5`,
`ZSTD_HcFindBestMatch_dedicatedDictSearch_6`, `ZSTD_HcFindBestMatch_dictMatchState_4`,
`ZSTD_HcFindBestMatch_dictMatchState_5`, `ZSTD_HcFindBestMatch_dictMatchState_6`,
`ZSTD_HcFindBestMatch_extDict_4`, `ZSTD_HcFindBestMatch_extDict_5`,
`ZSTD_HcFindBestMatch_extDict_6`, `ZSTD_HcFindBestMatch_noDict_4`,
`ZSTD_HcFindBestMatch_noDict_5`, `ZSTD_HcFindBestMatch_noDict_6`,
`ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4`, `ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5`,
`ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6`, `ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4`,
`ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5`, `ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6`,
`ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4`, `ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5`,
`ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6`, `ZSTD_RowFindBestMatch_dictMatchState_4_4`,
`ZSTD_RowFindBestMatch_dictMatchState_4_5`, `ZSTD_RowFindBestMatch_dictMatchState_4_6`,
`ZSTD_RowFindBestMatch_dictMatchState_5_4`, `ZSTD_RowFindBestMatch_dictMatchState_5_5`,
`ZSTD_RowFindBestMatch_dictMatchState_5_6`, `ZSTD_RowFindBestMatch_dictMatchState_6_4`,
`ZSTD_RowFindBestMatch_dictMatchState_6_5`, `ZSTD_RowFindBestMatch_dictMatchState_6_6`,
`ZSTD_RowFindBestMatch_extDict_4_4`, `ZSTD_RowFindBestMatch_extDict_4_5`,
`ZSTD_RowFindBestMatch_extDict_4_6`, `ZSTD_RowFindBestMatch_extDict_5_4`,
`ZSTD_RowFindBestMatch_extDict_5_5`, `ZSTD_RowFindBestMatch_extDict_5_6`,
`ZSTD_RowFindBestMatch_extDict_6_4`, `ZSTD_RowFindBestMatch_extDict_6_5`,
`ZSTD_RowFindBestMatch_extDict_6_6`, `ZSTD_RowFindBestMatch_noDict_4_4`,
`ZSTD_RowFindBestMatch_noDict_4_5`, `ZSTD_RowFindBestMatch_noDict_4_6`,
`ZSTD_RowFindBestMatch_noDict_5_4`, `ZSTD_RowFindBestMatch_noDict_5_5`,
`ZSTD_RowFindBestMatch_noDict_5_6`, `ZSTD_RowFindBestMatch_noDict_6_4`,
`ZSTD_RowFindBestMatch_noDict_6_5`, `ZSTD_RowFindBestMatch_noDict_6_6`, `ZSTD_VecMask_next`,
`ZSTD_compressBlock_btlazy2`, `ZSTD_compressBlock_btlazy2_dictMatchState`,
`ZSTD_compressBlock_btlazy2_extDict`, `ZSTD_compressBlock_greedy`,
`ZSTD_compressBlock_greedy_dedicatedDictSearch`,
`ZSTD_compressBlock_greedy_dedicatedDictSearch_row`, `ZSTD_compressBlock_greedy_dictMatchState`,
`ZSTD_compressBlock_greedy_dictMatchState_row`, `ZSTD_compressBlock_greedy_extDict`,
`ZSTD_compressBlock_greedy_extDict_row`, `ZSTD_compressBlock_greedy_row`,
`ZSTD_compressBlock_lazy`, `ZSTD_compressBlock_lazy2`,
`ZSTD_compressBlock_lazy2_dedicatedDictSearch`,
`ZSTD_compressBlock_lazy2_dedicatedDictSearch_row`, `ZSTD_compressBlock_lazy2_dictMatchState`,
`ZSTD_compressBlock_lazy2_dictMatchState_row`, `ZSTD_compressBlock_lazy2_extDict`,
`ZSTD_compressBlock_lazy2_extDict_row`, `ZSTD_compressBlock_lazy2_row`,
`ZSTD_compressBlock_lazy_dedicatedDictSearch`, `ZSTD_compressBlock_lazy_dedicatedDictSearch_row`,
`ZSTD_compressBlock_lazy_dictMatchState`, `ZSTD_compressBlock_lazy_dictMatchState_row`,
`ZSTD_compressBlock_lazy_extDict`, `ZSTD_compressBlock_lazy_extDict_row`,
`ZSTD_compressBlock_lazy_row`, `ZSTD_insertAndFindFirstIndex`, `ZSTD_row_getMatchMask`.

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

namespace Zstd.Proof.Inferred2.ZstdLazy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dedicatedDictSearch_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dedicatedDictSearch_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_4.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dedicatedDictSearch_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_4" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_4" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dedicatedDictSearch_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_4 (ZSTD_BtFindBestMatch_dedicatedDictSearch_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dedicatedDictSearch_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dedicatedDictSearch_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_5.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dedicatedDictSearch_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_5" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_5" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dedicatedDictSearch_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_5 (ZSTD_BtFindBestMatch_dedicatedDictSearch_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dedicatedDictSearch_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dedicatedDictSearch_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_6.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dedicatedDictSearch_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_6" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dedicatedDictSearch_6" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dedicatedDictSearch_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dedicatedDictSearch_6 (ZSTD_BtFindBestMatch_dedicatedDictSearch_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dictMatchState_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dictMatchState_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_4.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dictMatchState_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dictMatchState_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_4 (ZSTD_BtFindBestMatch_dictMatchState_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dictMatchState_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dictMatchState_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_5.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dictMatchState_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dictMatchState_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_5 (ZSTD_BtFindBestMatch_dictMatchState_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_dictMatchState_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_dictMatchState_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_6.retTy rv⌝

theorem ZSTD_BtFindBestMatch_dictMatchState_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_dictMatchState_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_dictMatchState_6 (ZSTD_BtFindBestMatch_dictMatchState_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_extDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_extDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_4.retTy rv⌝

theorem ZSTD_BtFindBestMatch_extDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_4" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_extDict_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_4 (ZSTD_BtFindBestMatch_extDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_extDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_extDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_5.retTy rv⌝

theorem ZSTD_BtFindBestMatch_extDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_5" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_extDict_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_5 (ZSTD_BtFindBestMatch_extDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_extDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_extDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_6.retTy rv⌝

theorem ZSTD_BtFindBestMatch_extDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_6" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_extDict_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_extDict_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_extDict_6 (ZSTD_BtFindBestMatch_extDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_noDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_noDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_4.retTy rv⌝

theorem ZSTD_BtFindBestMatch_noDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_4" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_noDict_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_4 (ZSTD_BtFindBestMatch_noDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_noDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_noDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_5.retTy rv⌝

theorem ZSTD_BtFindBestMatch_noDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_5" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_noDict_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_5 (ZSTD_BtFindBestMatch_noDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_BtFindBestMatch_noDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_BtFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_BtFindBestMatch_noDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_6.retTy rv⌝

theorem ZSTD_BtFindBestMatch_noDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_6" ++ prog.globalEnv).lookup "ZSTD_BtFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_BtFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_BtFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_BtFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_BtFindBestMatch_noDict_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_BtFindBestMatch_noDict_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_BtFindBestMatch_noDict_6 (ZSTD_BtFindBestMatch_noDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dedicatedDictSearch_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dedicatedDictSearch_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_4.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dedicatedDictSearch_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_4" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_4" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dedicatedDictSearch_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_4 (ZSTD_HcFindBestMatch_dedicatedDictSearch_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dedicatedDictSearch_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dedicatedDictSearch_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_5.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dedicatedDictSearch_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_5" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_5" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dedicatedDictSearch_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_5 (ZSTD_HcFindBestMatch_dedicatedDictSearch_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dedicatedDictSearch_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dedicatedDictSearch_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_6.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dedicatedDictSearch_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_6" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dedicatedDictSearch_6" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dedicatedDictSearch_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dedicatedDictSearch_6 (ZSTD_HcFindBestMatch_dedicatedDictSearch_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dictMatchState_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dictMatchState_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_4.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dictMatchState_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dictMatchState_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_4 (ZSTD_HcFindBestMatch_dictMatchState_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dictMatchState_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dictMatchState_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_5.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dictMatchState_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dictMatchState_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_5 (ZSTD_HcFindBestMatch_dictMatchState_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_dictMatchState_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_dictMatchState_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_6.retTy rv⌝

theorem ZSTD_HcFindBestMatch_dictMatchState_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_dictMatchState_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_dictMatchState_6 (ZSTD_HcFindBestMatch_dictMatchState_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_extDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_extDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_4.retTy rv⌝

theorem ZSTD_HcFindBestMatch_extDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_4" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_extDict_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_4 (ZSTD_HcFindBestMatch_extDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_extDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_extDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_5.retTy rv⌝

theorem ZSTD_HcFindBestMatch_extDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_5" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_extDict_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_5 (ZSTD_HcFindBestMatch_extDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_extDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_extDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_6.retTy rv⌝

theorem ZSTD_HcFindBestMatch_extDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_6" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_extDict_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_extDict_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_extDict_6 (ZSTD_HcFindBestMatch_extDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_noDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_noDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_4.retTy rv⌝

theorem ZSTD_HcFindBestMatch_noDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_4" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_noDict_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_4 (ZSTD_HcFindBestMatch_noDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_noDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_noDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_5.retTy rv⌝

theorem ZSTD_HcFindBestMatch_noDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_5" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_noDict_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_5 (ZSTD_HcFindBestMatch_noDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_HcFindBestMatch_noDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_HcFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_HcFindBestMatch_noDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_6.retTy rv⌝

theorem ZSTD_HcFindBestMatch_noDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_6" ++ prog.globalEnv).lookup "ZSTD_HcFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_HcFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_HcFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_HcFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_HcFindBestMatch_noDict_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_HcFindBestMatch_noDict_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_HcFindBestMatch_noDict_6 (ZSTD_HcFindBestMatch_noDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4 (ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5 (ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6 (ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4 (ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5 (ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6 (ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4 (ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5 (ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6 (ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_4_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_4_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_4_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_4_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_4 (ZSTD_RowFindBestMatch_dictMatchState_4_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_4_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_4_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_4_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_4_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_5 (ZSTD_RowFindBestMatch_dictMatchState_4_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_4_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_4_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_4_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_4_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_4_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_4_6 (ZSTD_RowFindBestMatch_dictMatchState_4_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_5_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_5_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_5_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_5_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_4 (ZSTD_RowFindBestMatch_dictMatchState_5_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_5_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_5_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_5_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_5_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_5 (ZSTD_RowFindBestMatch_dictMatchState_5_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_5_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_5_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_5_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_5_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_5_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_5_6 (ZSTD_RowFindBestMatch_dictMatchState_5_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_6_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_6_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_6_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_6_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_4 (ZSTD_RowFindBestMatch_dictMatchState_6_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_6_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_6_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_6_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_6_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_5 (ZSTD_RowFindBestMatch_dictMatchState_6_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_dictMatchState_6_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_dictMatchState_6_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_dictMatchState_6_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_dictMatchState_6_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_dictMatchState_6_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_dictMatchState_6_6 (ZSTD_RowFindBestMatch_dictMatchState_6_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_4_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_4_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_4_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_4_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_4 (ZSTD_RowFindBestMatch_extDict_4_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_4_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_4_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_4_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_4_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_5 (ZSTD_RowFindBestMatch_extDict_4_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_4_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_4_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_4_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_4_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_4_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_4_6 (ZSTD_RowFindBestMatch_extDict_4_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_5_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_5_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_5_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_5_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_4 (ZSTD_RowFindBestMatch_extDict_5_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_5_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_5_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_5_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_5_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_5 (ZSTD_RowFindBestMatch_extDict_5_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_5_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_5_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_5_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_5_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_5_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_5_6 (ZSTD_RowFindBestMatch_extDict_5_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_6_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_6_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_6_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_6_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_4 (ZSTD_RowFindBestMatch_extDict_6_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_6_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_6_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_6_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_6_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_5 (ZSTD_RowFindBestMatch_extDict_6_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_extDict_6_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_extDict_6_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_extDict_6_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_extDict_6_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_extDict_6_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_extDict_6_6 (ZSTD_RowFindBestMatch_extDict_6_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_4_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_4_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_4_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_4_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_4 (ZSTD_RowFindBestMatch_noDict_4_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_4_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_4_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_4_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_4_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_5 (ZSTD_RowFindBestMatch_noDict_4_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_4_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_4_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_4_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_4_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_4_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_4_6 (ZSTD_RowFindBestMatch_noDict_4_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_5_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_5_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_5_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_5_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_4 (ZSTD_RowFindBestMatch_noDict_5_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_5_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_5_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_5_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_5_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_5 (ZSTD_RowFindBestMatch_noDict_5_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_5_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_5_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_5_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_5_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_5_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_5_6 (ZSTD_RowFindBestMatch_noDict_5_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_6_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_6_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_4.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_4.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_6_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_4" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_6_4" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_4 (ZSTD_RowFindBestMatch_noDict_6_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_6_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_6_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_5.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_5.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_6_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_5" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_6_5" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_5 (ZSTD_RowFindBestMatch_noDict_6_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_RowFindBestMatch_noDict_6_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_RowFindBestMatch`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_RowFindBestMatch_noDict_6_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_6.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_6.retTy rv⌝

theorem ZSTD_RowFindBestMatch_noDict_6_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_6" ++ prog.globalEnv).lookup "ZSTD_RowFindBestMatch" = none)
    (hce0 : enumConst? prog.tags "ZSTD_RowFindBestMatch" = none)
    (hcp0 : prog.fnProtos "ZSTD_RowFindBestMatch" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_RowFindBestMatch" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.typedef "size_t" (.int .u64))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_RowFindBestMatch_noDict_6_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_RowFindBestMatch_noDict_6_6" Zstd.ZstdLazy.sourceTU_fn_ZSTD_RowFindBestMatch_noDict_6_6 (ZSTD_RowFindBestMatch_noDict_6_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_VecMask_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_countTrailingZeros64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_VecMask_next_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_VecMask_next.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_VecMask_next.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_VecMask_next.retTy rv⌝

theorem ZSTD_VecMask_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_VecMask_next" ++ prog.globalEnv).lookup "ZSTD_countTrailingZeros64" = none)
    (hce0 : enumConst? prog.tags "ZSTD_countTrailingZeros64" = none)
    (hcp0 : prog.fnProtos "ZSTD_countTrailingZeros64" = some ((PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_countTrailingZeros64" (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_VecMask_next" Zstd.ZstdLazy.sourceTU_fn_ZSTD_VecMask_next (ZSTD_VecMask_next_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_btlazy2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btlazy2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2.retTy rv⌝

theorem ZSTD_compressBlock_btlazy2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_binaryTree" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2" ++ prog.globalEnv).lookup "search_binaryTree" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_btlazy2" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btlazy2" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2 (ZSTD_compressBlock_btlazy2_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_btlazy2_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btlazy2_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_btlazy2_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_binaryTree" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2_dictMatchState" ++ prog.globalEnv).lookup "search_binaryTree" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_btlazy2_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btlazy2_dictMatchState" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_dictMatchState (ZSTD_compressBlock_btlazy2_dictMatchState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_btlazy2_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btlazy2_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_extDict.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_extDict.retTy rv⌝

theorem ZSTD_compressBlock_btlazy2_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_binaryTree" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btlazy2_extDict" ++ prog.globalEnv).lookup "search_binaryTree" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btlazy2_extDict" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_btlazy2_extDict (ZSTD_compressBlock_btlazy2_extDict_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy.retTy rv⌝

theorem ZSTD_compressBlock_greedy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy (ZSTD_compressBlock_greedy_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_dedicatedDictSearch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_dedicatedDictSearch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch.retTy rv⌝

theorem ZSTD_compressBlock_greedy_dedicatedDictSearch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_dedicatedDictSearch" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch (ZSTD_compressBlock_greedy_dedicatedDictSearch_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_dedicatedDictSearch_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_dedicatedDictSearch_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch_row.retTy rv⌝

theorem ZSTD_compressBlock_greedy_dedicatedDictSearch_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_dedicatedDictSearch_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dedicatedDictSearch_row (ZSTD_compressBlock_greedy_dedicatedDictSearch_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_greedy_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_dictMatchState" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState (ZSTD_compressBlock_greedy_dictMatchState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_dictMatchState_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_dictMatchState_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState_row.retTy rv⌝

theorem ZSTD_compressBlock_greedy_dictMatchState_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_dictMatchState_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_dictMatchState_row (ZSTD_compressBlock_greedy_dictMatchState_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict.retTy rv⌝

theorem ZSTD_compressBlock_greedy_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_extDict" ++ prog.globalEnv).lookup "search_hashChain" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_extDict" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict (ZSTD_compressBlock_greedy_extDict_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_extDict_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_extDict_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict_row.retTy rv⌝

theorem ZSTD_compressBlock_greedy_extDict_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_extDict_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_extDict_row" ++ prog.globalEnv).lookup "search_rowHash" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_extDict_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_extDict_row (ZSTD_compressBlock_greedy_extDict_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_greedy_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_greedy_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_row.retTy rv⌝

theorem ZSTD_compressBlock_greedy_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_greedy_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_greedy_row" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_greedy_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_greedy_row (ZSTD_compressBlock_greedy_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy.retTy rv⌝

theorem ZSTD_compressBlock_lazy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy (ZSTD_compressBlock_lazy_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2 (ZSTD_compressBlock_lazy2_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_dedicatedDictSearch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_dedicatedDictSearch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_dedicatedDictSearch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_dedicatedDictSearch" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch (ZSTD_compressBlock_lazy2_dedicatedDictSearch_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_dedicatedDictSearch_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_dedicatedDictSearch_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_dedicatedDictSearch_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_dedicatedDictSearch_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dedicatedDictSearch_row (ZSTD_compressBlock_lazy2_dedicatedDictSearch_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_dictMatchState" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState (ZSTD_compressBlock_lazy2_dictMatchState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_dictMatchState_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_dictMatchState_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_dictMatchState_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_dictMatchState_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_dictMatchState_row (ZSTD_compressBlock_lazy2_dictMatchState_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_extDict" ++ prog.globalEnv).lookup "search_hashChain" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_extDict" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict (ZSTD_compressBlock_lazy2_extDict_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_extDict_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_extDict_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_extDict_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_extDict_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_extDict_row" ++ prog.globalEnv).lookup "search_rowHash" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_extDict_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_extDict_row (ZSTD_compressBlock_lazy2_extDict_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy2_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy2_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy2_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy2_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy2_row" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy2_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy2_row (ZSTD_compressBlock_lazy2_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_dedicatedDictSearch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_dedicatedDictSearch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch.retTy rv⌝

theorem ZSTD_compressBlock_lazy_dedicatedDictSearch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_dedicatedDictSearch" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch (ZSTD_compressBlock_lazy_dedicatedDictSearch_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_dedicatedDictSearch_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_dedicatedDictSearch_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy_dedicatedDictSearch_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dedicatedDictSearch" = some 3)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy_dedicatedDictSearch_row" ++ prog.globalEnv).lookup "ZSTD_dedicatedDictSearch" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_dedicatedDictSearch_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dedicatedDictSearch_row (ZSTD_compressBlock_lazy_dedicatedDictSearch_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_lazy_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState" ++ prog.globalEnv).lookup "search_hashChain" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_dictMatchState" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState (ZSTD_compressBlock_lazy_dictMatchState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_dictMatchState_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_dictMatchState_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy_dictMatchState_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy_dictMatchState_row" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_dictMatchState_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_dictMatchState_row (ZSTD_compressBlock_lazy_dictMatchState_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict.retTy rv⌝

theorem ZSTD_compressBlock_lazy_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_hashChain" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_extDict" ++ prog.globalEnv).lookup "search_hashChain" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_extDict" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict (ZSTD_compressBlock_lazy_extDict_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_extDict_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_extDict_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy_extDict_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_extDict_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_extDict_row" ++ prog.globalEnv).lookup "search_rowHash" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_extDict_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_extDict_row (ZSTD_compressBlock_lazy_extDict_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_lazy_row`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_lazy_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_lazy_row_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_row.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_row.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_row.retTy rv⌝

theorem ZSTD_compressBlock_lazy_row_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_row" ++ prog.globalEnv).lookup "ZSTD_compressBlock_lazy_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_lazy_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_lazy_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_lazy_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "searchMethod_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "search_rowHash" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_lazy_row" ++ prog.globalEnv).lookup "search_rowHash" = none)
    (hen1 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_compressBlock_lazy_row" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_lazy_row" Zstd.ZstdLazy.sourceTU_fn_ZSTD_compressBlock_lazy_row (ZSTD_compressBlock_lazy_row_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_insertAndFindFirstIndex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_insertAndFindFirstIndex_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_insertAndFindFirstIndex_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_insertAndFindFirstIndex.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_insertAndFindFirstIndex.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 256) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_insertAndFindFirstIndex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1)

theorem ZSTD_insertAndFindFirstIndex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_insertAndFindFirstIndex" ++ prog.globalEnv).lookup "ZSTD_insertAndFindFirstIndex_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_insertAndFindFirstIndex_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_insertAndFindFirstIndex_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_insertAndFindFirstIndex_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_insertAndFindFirstIndex" Zstd.ZstdLazy.sourceTU_fn_ZSTD_insertAndFindFirstIndex (ZSTD_insertAndFindFirstIndex_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_row_getMatchMask`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_row_getSSEMask`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_row_getMatchMask_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_getMatchMask.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_getMatchMask.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .int .u32 g.2.2.2.1, .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [ofIntCast IntKind.i32   (if IntKind.u32.signed = true then    (BitVec.ofInt IntKind.u32.bits      ((if IntKind.u32.signed = true then         (BitVec.ofInt IntKind.u32.bits           (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toInt        else         (↑(BitVec.ofInt IntKind.u32.bits             (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toNat :          Int)).tdiv       (if IntKind.u32.signed = true then        (BitVec.ofInt IntKind.u32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :         Int)))).toInt   else    (↑(BitVec.ofInt IntKind.u32.bits        ((if IntKind.u32.signed = true then           (BitVec.ofInt IntKind.u32.bits             (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toInt          else           (↑(BitVec.ofInt IntKind.u32.bits               (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toNat :            Int)).tdiv         (if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :           Int)))).toNat :     Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u8 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_getMatchMask.retTy rv⌝

theorem ZSTD_row_getMatchMask_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_row_getMatchMask" ++ prog.globalEnv).lookup "ZSTD_row_getSSEMask" = none)
    (hce0 : enumConst? prog.tags "ZSTD_row_getSSEMask" = none)
    (hcp0 : prog.fnProtos "ZSTD_row_getSSEMask" = some ((PCMFnSpec.handed [(.int .i32), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "ZSTD_VecMask" (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "ZSTD_VecMask" (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "ZSTD_VecMask" (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_row_getSSEMask" (PCMFnSpec.handed [(.int .i32), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "ZSTD_VecMask" (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_row_getMatchMask" Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_getMatchMask (ZSTD_row_getMatchMask_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdLazy
