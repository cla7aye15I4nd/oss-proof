import Zstd.Code.lib.decompress.«huf_decompress.c»
import Zstd.Proof.Inferred.EntropyCommon
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/decompress/huf_decompress.c`: bodies that call functions

`HUF_DEltX1_set4`, `HUF_buildDEltX2U32`, `HUF_buildDEltX2U64`,
`HUF_decompress1X1_usingDTable_internal`, `HUF_decompress1X1_usingDTable_internal_bmi2`,
`HUF_decompress1X1_usingDTable_internal_default`, `HUF_decompress1X2_usingDTable_internal`,
`HUF_decompress1X2_usingDTable_internal_bmi2`, `HUF_decompress1X2_usingDTable_internal_default`,
`HUF_decompress4X1_usingDTable_internal_bmi2`, `HUF_decompress4X1_usingDTable_internal_default`,
`HUF_decompress4X2_usingDTable_internal_bmi2`, `HUF_decompress4X2_usingDTable_internal_default`,
`HUF_decompress4X_hufOnly_wksp`.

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

namespace Zstd.Proof.Inferred2.HufDecompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_DEltX1_set4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `MEM_isLittleEndian`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_DEltX1_set4_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_DEltX1_set4.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_DEltX1_set4.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_DEltX1_set4.retTy rv⌝

theorem HUF_DEltX1_set4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HUF_DEltX1_set4" ++ prog.globalEnv).lookup "MEM_isLittleEndian" = none)
    (hce0 : enumConst? prog.tags "MEM_isLittleEndian" = none)
    (hcp0 : prog.fnProtos "MEM_isLittleEndian" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_isLittleEndian" (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HUF_DEltX1_set4" Zstd.HufDecompress.sourceTU_fn_HUF_DEltX1_set4 (HUF_DEltX1_set4_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_buildDEltX2U32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `MEM_isLittleEndian`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_buildDEltX2U32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U32.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U32.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2.1, .int .u32 g.2.2.1, .int .i32 g.2.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U32.retTy rv⌝

theorem HUF_buildDEltX2U32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HUF_buildDEltX2U32" ++ prog.globalEnv).lookup "MEM_isLittleEndian" = none)
    (hce0 : enumConst? prog.tags "MEM_isLittleEndian" = none)
    (hcp0 : prog.fnProtos "MEM_isLittleEndian" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_isLittleEndian" (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HUF_buildDEltX2U32" Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U32 (HUF_buildDEltX2U32_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_buildDEltX2U64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_buildDEltX2U32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_buildDEltX2U64_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U64.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U64.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 16 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2.1, .int .u16 g.2.2.1, .int .i32 g.2.2.2.1]⌝ ∗
    P0 g.2.2.2.2 [Val.int IntKind.u32 g.1, Val.int IntKind.u32 g.2.1,  ofIntCast IntKind.u32 (if IntKind.u16.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)), Val.int IntKind.i32 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U64.retTy rv⌝

theorem HUF_buildDEltX2U64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_buildDEltX2U64" ++ prog.globalEnv).lookup "HUF_buildDEltX2U32" = none)
    (hce0 : enumConst? prog.tags "HUF_buildDEltX2U32" = none)
    (hcp0 : prog.fnProtos "HUF_buildDEltX2U32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.int .i32)] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.int .i32)] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.int .i32)] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_buildDEltX2U32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.int .i32)] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0)) :
    PCMBodyValid prog cfg ext n "HUF_buildDEltX2U64" Zstd.HufDecompress.sourceTU_fn_HUF_buildDEltX2U64 (HUF_buildDEltX2U64_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, _x3, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X1_usingDTable_internal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X1_usingDTable_internal_bmi2`, `HUF_decompress1X1_usingDTable_internal_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X1_usingDTable_internal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal.retTy rv⌝

theorem HUF_decompress1X1_usingDTable_internal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X1_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_decompress1X1_usingDTable_internal_bmi2" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X1_usingDTable_internal_bmi2" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X1_usingDTable_internal_bmi2" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X1_usingDTable_internal_bmi2" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "HUF_decompress1X1_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_decompress1X1_usingDTable_internal_default" = none)
    (hce1 : enumConst? prog.tags "HUF_decompress1X1_usingDTable_internal_default" = none)
    (hcp1 : prog.fnProtos "HUF_decompress1X1_usingDTable_internal_default" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X1_usingDTable_internal_default" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1))
    (hen0 : enumConst? prog.tags "HUF_flags_bmi2" = some 1)
    (hgl0 : (prog.fnStatics "HUF_decompress1X1_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_flags_bmi2" = none) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X1_usingDTable_internal" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal (HUF_decompress1X1_usingDTable_internal_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, _x5, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X1_usingDTable_internal_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X1_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X1_usingDTable_internal_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_bmi2.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_bmi2.retTy rv⌝

theorem HUF_decompress1X1_usingDTable_internal_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X1_usingDTable_internal_bmi2" ++ prog.globalEnv).lookup "HUF_decompress1X1_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X1_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X1_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X1_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X1_usingDTable_internal_bmi2" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_bmi2 (HUF_decompress1X1_usingDTable_internal_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X1_usingDTable_internal_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X1_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X1_usingDTable_internal_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_default.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_default.retTy rv⌝

theorem HUF_decompress1X1_usingDTable_internal_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X1_usingDTable_internal_default" ++ prog.globalEnv).lookup "HUF_decompress1X1_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X1_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X1_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X1_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X1_usingDTable_internal_default" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X1_usingDTable_internal_default (HUF_decompress1X1_usingDTable_internal_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X2_usingDTable_internal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X2_usingDTable_internal_bmi2`, `HUF_decompress1X2_usingDTable_internal_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X2_usingDTable_internal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal.retTy rv⌝

theorem HUF_decompress1X2_usingDTable_internal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X2_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_decompress1X2_usingDTable_internal_bmi2" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X2_usingDTable_internal_bmi2" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X2_usingDTable_internal_bmi2" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X2_usingDTable_internal_bmi2" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "HUF_decompress1X2_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_decompress1X2_usingDTable_internal_default" = none)
    (hce1 : enumConst? prog.tags "HUF_decompress1X2_usingDTable_internal_default" = none)
    (hcp1 : prog.fnProtos "HUF_decompress1X2_usingDTable_internal_default" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X2_usingDTable_internal_default" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P1))
    (hen0 : enumConst? prog.tags "HUF_flags_bmi2" = some 1)
    (hgl0 : (prog.fnStatics "HUF_decompress1X2_usingDTable_internal" ++ prog.globalEnv).lookup "HUF_flags_bmi2" = none) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X2_usingDTable_internal" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal (HUF_decompress1X2_usingDTable_internal_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, _x5, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X2_usingDTable_internal_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X2_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X2_usingDTable_internal_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_bmi2.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_bmi2.retTy rv⌝

theorem HUF_decompress1X2_usingDTable_internal_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X2_usingDTable_internal_bmi2" ++ prog.globalEnv).lookup "HUF_decompress1X2_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X2_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X2_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X2_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X2_usingDTable_internal_bmi2" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_bmi2 (HUF_decompress1X2_usingDTable_internal_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress1X2_usingDTable_internal_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress1X2_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress1X2_usingDTable_internal_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_default.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_default.retTy rv⌝

theorem HUF_decompress1X2_usingDTable_internal_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress1X2_usingDTable_internal_default" ++ prog.globalEnv).lookup "HUF_decompress1X2_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress1X2_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress1X2_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress1X2_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress1X2_usingDTable_internal_default" Zstd.HufDecompress.sourceTU_fn_HUF_decompress1X2_usingDTable_internal_default (HUF_decompress1X2_usingDTable_internal_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress4X1_usingDTable_internal_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress4X1_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress4X1_usingDTable_internal_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_bmi2.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_bmi2.retTy rv⌝

theorem HUF_decompress4X1_usingDTable_internal_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress4X1_usingDTable_internal_bmi2" ++ prog.globalEnv).lookup "HUF_decompress4X1_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress4X1_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress4X1_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X1_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress4X1_usingDTable_internal_bmi2" Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_bmi2 (HUF_decompress4X1_usingDTable_internal_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress4X1_usingDTable_internal_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress4X1_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress4X1_usingDTable_internal_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_default.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_default.retTy rv⌝

theorem HUF_decompress4X1_usingDTable_internal_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress4X1_usingDTable_internal_default" ++ prog.globalEnv).lookup "HUF_decompress4X1_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress4X1_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress4X1_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X1_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress4X1_usingDTable_internal_default" Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X1_usingDTable_internal_default (HUF_decompress4X1_usingDTable_internal_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress4X2_usingDTable_internal_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress4X2_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress4X2_usingDTable_internal_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_bmi2.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_bmi2.retTy rv⌝

theorem HUF_decompress4X2_usingDTable_internal_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress4X2_usingDTable_internal_bmi2" ++ prog.globalEnv).lookup "HUF_decompress4X2_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress4X2_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress4X2_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X2_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress4X2_usingDTable_internal_bmi2" Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_bmi2 (HUF_decompress4X2_usingDTable_internal_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress4X2_usingDTable_internal_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_decompress4X2_usingDTable_internal_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress4X2_usingDTable_internal_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_default.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_default.retTy rv⌝

theorem HUF_decompress4X2_usingDTable_internal_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress4X2_usingDTable_internal_default" ++ prog.globalEnv).lookup "HUF_decompress4X2_usingDTable_internal_body" = none)
    (hce0 : enumConst? prog.tags "HUF_decompress4X2_usingDTable_internal_body" = none)
    (hcp0 : prog.fnProtos "HUF_decompress4X2_usingDTable_internal_body" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X2_usingDTable_internal_body" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_decompress4X2_usingDTable_internal_default" Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X2_usingDTable_internal_default (HUF_decompress4X2_usingDTable_internal_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_decompress4X_hufOnly_wksp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_selectDecoder`, `HUF_decompress4X2_DCtx_wksp`, `HUF_decompress4X1_DCtx_wksp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_decompress4X_hufOnly_wksp_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X_hufOnly_wksp.params.map (·.ty)
  retTy := Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X_hufOnly_wksp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.int IntKind.u64 g.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X_hufOnly_wksp.retTy rv⌝

theorem HUF_decompress4X_hufOnly_wksp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_decompress4X_hufOnly_wksp" ++ prog.globalEnv).lookup "HUF_selectDecoder" = none)
    (hce0 : enumConst? prog.tags "HUF_selectDecoder" = none)
    (hcp0 : prog.fnProtos "HUF_selectDecoder" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_selectDecoder" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hcl1 : (prog.fnStatics "HUF_decompress4X_hufOnly_wksp" ++ prog.globalEnv).lookup "HUF_decompress4X2_DCtx_wksp" = none)
    (hce1 : enumConst? prog.tags "HUF_decompress4X2_DCtx_wksp" = none)
    (hcp1 : prog.fnProtos "HUF_decompress4X2_DCtx_wksp" = some ((PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X2_DCtx_wksp" (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "HUF_decompress4X_hufOnly_wksp" ++ prog.globalEnv).lookup "HUF_decompress4X1_DCtx_wksp" = none)
    (hce2 : enumConst? prog.tags "HUF_decompress4X1_DCtx_wksp" = none)
    (hcp2 : prog.fnProtos "HUF_decompress4X1_DCtx_wksp" = some ((PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "HUF_decompress4X1_DCtx_wksp" (PCMFnSpec.handed [(.ptr (.typedef "HUF_DTable" (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P2))
    (hen0 : enumConst? prog.tags "ZSTD_error_dstSize_tooSmall" = some 70)
    (hgl0 : (prog.fnStatics "HUF_decompress4X_hufOnly_wksp" ++ prog.globalEnv).lookup "ZSTD_error_dstSize_tooSmall" = none)
    (hen1 : enumConst? prog.tags "ZSTD_error_corruption_detected" = some 20)
    (hgl1 : (prog.fnStatics "HUF_decompress4X_hufOnly_wksp" ++ prog.globalEnv).lookup "ZSTD_error_corruption_detected" = none) :
    PCMBodyValid prog cfg ext n "HUF_decompress4X_hufOnly_wksp" Zstd.HufDecompress.sourceTU_fn_HUF_decompress4X_hufOnly_wksp (HUF_decompress4X_hufOnly_wksp_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, _x6, _x7, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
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
  subst _ha3
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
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

end Zstd.Proof.Inferred2.HufDecompress
