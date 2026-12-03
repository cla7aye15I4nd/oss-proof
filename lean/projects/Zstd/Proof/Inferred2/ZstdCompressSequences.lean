import Zstd.Code.lib.compress.«zstd_compress_sequences.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_compress_sequences.c`: bodies that call functions

`ZSTD_encodeSequences_bmi2`, `ZSTD_encodeSequences_default`.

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

namespace Zstd.Proof.Inferred2.ZstdCompressSequences

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_encodeSequences_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_encodeSequences_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_encodeSequences_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_bmi2.retTy rv⌝

theorem ZSTD_encodeSequences_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_encodeSequences_bmi2" ++ prog.globalEnv).lookup "ZSTD_encodeSequences_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_encodeSequences_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_encodeSequences_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_encodeSequences_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_encodeSequences_bmi2" Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_bmi2 (ZSTD_encodeSequences_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, _x9, _x10, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  injection _ha10 with _ _hb10
  replace _hb10 := _hb10.symm
  subst _hb10
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_encodeSequences_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_encodeSequences_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_encodeSequences_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_default.params.map (·.ty)
  retTy := Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_default.retTy rv⌝

theorem ZSTD_encodeSequences_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_encodeSequences_default" ++ prog.globalEnv).lookup "ZSTD_encodeSequences_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_encodeSequences_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_encodeSequences_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_encodeSequences_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "SeqDef" (.structTy "SeqDef_s")))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_encodeSequences_default" Zstd.ZstdCompressSequences.sourceTU_fn_ZSTD_encodeSequences_default (ZSTD_encodeSequences_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, _x9, _x10, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  injection _ha10 with _ _hb10
  replace _hb10 := _hb10.symm
  subst _hb10
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdCompressSequences
