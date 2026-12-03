import Libunistring.Code.lib.«striconveh.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/striconveh.c`: bodies that call functions

`libunistring_mem_cd_iconveh`, `u16_mbtouc`, `u16_mbtouc_unsafe`, `u16_uctomb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libunistring/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred2.LibStriconveh

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_mem_cd_iconveh`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mem_cd_iconveh_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def libunistring_mem_cd_iconveh_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Striconveh.sourceTU_fn_libunistring_mem_cd_iconveh.params.map (·.ty)
  retTy := Libunistring.Lib.Striconveh.sourceTU_fn_libunistring_mem_cd_iconveh.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int (if True then IntKind.u32 else IntKind.i32) g.2.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.Lib.Striconveh.sourceTU_fn_libunistring_mem_cd_iconveh.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "iconv_t" (.ptr .void)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem libunistring_mem_cd_iconveh_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_mem_cd_iconveh" ++ prog.globalEnv).lookup "mem_cd_iconveh_internal" = none)
    (hce0 : enumConst? prog.tags "mem_cd_iconveh_internal" = none)
    (hcp0 : prog.fnProtos "mem_cd_iconveh_internal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.enumTy "iconv_ilseq_handler" true), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.enumTy "iconv_ilseq_handler" true), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.enumTy "iconv_ilseq_handler" true), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mem_cd_iconveh_internal" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.typedef "iconv_t" (.ptr .void)), (.enumTy "iconv_ilseq_handler" true), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("cd", (.typedef "iconv_t" (.ptr .void))), ("cd1", (.typedef "iconv_t" (.ptr .void))), ("cd2", (.typedef "iconv_t" (.ptr .void)))]) "cd" = some (0, (.typedef "iconv_t" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("cd", (.typedef "iconv_t" (.ptr .void))), ("cd1", (.typedef "iconv_t" (.ptr .void))), ("cd2", (.typedef "iconv_t" (.ptr .void)))]) "cd1" = some (8, (.typedef "iconv_t" (.ptr .void))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("cd", (.typedef "iconv_t" (.ptr .void))), ("cd1", (.typedef "iconv_t" (.ptr .void))), ("cd2", (.typedef "iconv_t" (.ptr .void)))]) "cd2" = some (16, (.typedef "iconv_t" (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "libunistring_mem_cd_iconveh" Libunistring.Lib.Striconveh.sourceTU_fn_libunistring_mem_cd_iconveh (libunistring_mem_cd_iconveh_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, b5, o5, b6, o6, q, v0, v1, v2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha2
  subst _ha4
  subst _ha5
  subst _ha6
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

/-- `u16_mbtouc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `u16_mbtouc_aux`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u16_mbtouc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc.params.map (·.ty)
  retTy := Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 16 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) (.int .u16 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc.retTy rv⌝

theorem u16_mbtouc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u16_mbtouc" ++ prog.globalEnv).lookup "u16_mbtouc_aux" = none)
    (hce0 : enumConst? prog.tags "u16_mbtouc_aux" = none)
    (hcp0 : prog.fnProtos "u16_mbtouc_aux" = some ((PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "u16_mbtouc_aux" (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "u16_mbtouc" Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc (u16_mbtouc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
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

/-- `u16_mbtouc_unsafe`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `u16_mbtouc_unsafe_aux`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u16_mbtouc_unsafe_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc_unsafe.params.map (·.ty)
  retTy := Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc_unsafe.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 16 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) (.int .u16 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc_unsafe.retTy rv⌝

theorem u16_mbtouc_unsafe_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u16_mbtouc_unsafe" ++ prog.globalEnv).lookup "u16_mbtouc_unsafe_aux" = none)
    (hce0 : enumConst? prog.tags "u16_mbtouc_unsafe_aux" = none)
    (hcp0 : prog.fnProtos "u16_mbtouc_unsafe_aux" = some ((PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "u16_mbtouc_unsafe_aux" (PCMFnSpec.handed [(.ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "u16_mbtouc_unsafe" Libunistring.Lib.Striconveh.sourceTU_fn_u16_mbtouc_unsafe (u16_mbtouc_unsafe_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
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

/-- `u16_uctomb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `u16_uctomb_aux`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u16_uctomb_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Striconveh.sourceTU_fn_u16_uctomb.params.map (·.ty)
  retTy := Libunistring.Lib.Striconveh.sourceTU_fn_u16_uctomb.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockMeta × List Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .i64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.1.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u16) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.i64 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Striconveh.sourceTU_fn_u16_uctomb.retTy rv⌝

theorem u16_uctomb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u16_uctomb" ++ prog.globalEnv).lookup "u16_uctomb_aux" = none)
    (hce0 : enumConst? prog.tags "u16_uctomb_aux" = none)
    (hcp0 : prog.fnProtos "u16_uctomb_aux" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "ptrdiff_t" (.int .i64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "ptrdiff_t" (.int .i64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "ptrdiff_t" (.int .i64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "u16_uctomb_aux" (PCMFnSpec.handed [(.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "ptrdiff_t" (.int .i64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "u16_uctomb" Libunistring.Lib.Striconveh.sourceTU_fn_u16_uctomb (u16_uctomb_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, vs0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Libunistring.Proof.Inferred2.LibStriconveh
