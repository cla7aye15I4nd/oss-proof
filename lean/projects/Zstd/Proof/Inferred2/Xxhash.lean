import Zstd.Code.lib.common.«xxhash.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/common/xxhash.c`: bodies that call functions

`XXH64_mergeRound`, `XXH_free`, `XXH_malloc`, `XXH_memcpy`, `ZSTD_XXH32`, `ZSTD_XXH32_copyState`,
`ZSTD_XXH32_createState`, `ZSTD_XXH32_freeState`, `ZSTD_XXH32_hashFromCanonical`, `ZSTD_XXH64`,
`ZSTD_XXH64_copyState`, `ZSTD_XXH64_createState`, `ZSTD_XXH64_freeState`,
`ZSTD_XXH64_hashFromCanonical`.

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

namespace Zstd.Proof.Inferred2.Xxhash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH64_mergeRound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH64_round`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH64_mergeRound_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH64_mergeRound.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH64_mergeRound.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.u64 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH64_mergeRound.retTy rv⌝

theorem XXH64_mergeRound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "XXH64_mergeRound" ++ prog.globalEnv).lookup "XXH64_round" = none)
    (hce0 : enumConst? prog.tags "XXH64_round" = none)
    (hcp0 : prog.fnProtos "XXH64_round" = some ((PCMFnSpec.handed [(.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).retTy, (PCMFnSpec.handed [(.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH64_round" (PCMFnSpec.handed [(.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0)) :
    PCMBodyValid prog cfg ext n "XXH64_mergeRound" Zstd.Xxhash.sourceTU_fn_XXH64_mergeRound (XXH64_mergeRound_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH_free.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH_free.retTy rv⌝

theorem XXH_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "XXH_free" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "XXH_free" Zstd.Xxhash.sourceTU_fn_XXH_free (XXH_free_inferred_spec prog.tags P0) := by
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

/-- `XXH_malloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH_malloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH_malloc.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH_malloc.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH_malloc.retTy rv⌝

theorem XXH_malloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "XXH_malloc" ++ prog.globalEnv).lookup "malloc" = none)
    (hce0 : enumConst? prog.tags "malloc" = none)
    (hcp0 : prog.fnProtos "malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "XXH_malloc" Zstd.Xxhash.sourceTU_fn_XXH_malloc (XXH_malloc_inferred_spec prog.tags P0) := by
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

/-- `XXH_memcpy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH_memcpy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH_memcpy.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH_memcpy.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH_memcpy.retTy rv⌝

theorem XXH_memcpy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "XXH_memcpy" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "XXH_memcpy" Zstd.Xxhash.sourceTU_fn_XXH_memcpy (XXH_memcpy_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH32_endian_align`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH32_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32.retTy rv⌝

theorem ZSTD_XXH32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH32" ++ prog.globalEnv).lookup "XXH32_endian_align" = none)
    (hce0 : enumConst? prog.tags "XXH32_endian_align" = none)
    (hcp0 : prog.fnProtos "XXH32_endian_align" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH32_endian_align" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hen0 : enumConst? prog.tags "XXH_unaligned" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_XXH32" ++ prog.globalEnv).lookup "XXH_unaligned" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH32" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32 (ZSTD_XXH32_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_XXH32_copyState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH32_copyState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_copyState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_copyState.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "XXH32_state_t" (CTy.structTy "XXH32_state_s"))))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_copyState.retTy rv⌝

theorem ZSTD_XXH32_copyState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH32_copyState" ++ prog.globalEnv).lookup "XXH_memcpy" = none)
    (hce0 : enumConst? prog.tags "XXH_memcpy" = none)
    (hcp0 : prog.fnProtos "XXH_memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH32_copyState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_copyState (ZSTD_XXH32_copyState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH32_createState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH32_createState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_createState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_createState.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "XXH32_state_t" (CTy.structTy "XXH32_state_s"))))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_createState.retTy rv⌝

theorem ZSTD_XXH32_createState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH32_createState" ++ prog.globalEnv).lookup "XXH_malloc" = none)
    (hce0 : enumConst? prog.tags "XXH_malloc" = none)
    (hcp0 : prog.fnProtos "XXH_malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH32_createState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_createState (ZSTD_XXH32_createState_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_XXH32_freeState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH32_freeState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_freeState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_freeState.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_freeState.retTy rv⌝

theorem ZSTD_XXH32_freeState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH32_freeState" ++ prog.globalEnv).lookup "XXH_free" = none)
    (hce0 : enumConst? prog.tags "XXH_free" = none)
    (hcp0 : prog.fnProtos "XXH_free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hen0 : enumConst? prog.tags "XXH_OK" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_XXH32_freeState" ++ prog.globalEnv).lookup "XXH_OK" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH32_freeState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_freeState (ZSTD_XXH32_freeState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH32_hashFromCanonical`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_readBE32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH32_hashFromCanonical_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_hashFromCanonical.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_hashFromCanonical.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_hashFromCanonical.retTy rv⌝

theorem ZSTD_XXH32_hashFromCanonical_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH32_hashFromCanonical" ++ prog.globalEnv).lookup "XXH_readBE32" = none)
    (hce0 : enumConst? prog.tags "XXH_readBE32" = none)
    (hcp0 : prog.fnProtos "XXH_readBE32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_readBE32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u32" (.typedef "XXH32_hash_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH32_hashFromCanonical" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH32_hashFromCanonical (ZSTD_XXH32_hashFromCanonical_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH64_endian_align`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH64_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64.retTy rv⌝

theorem ZSTD_XXH64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH64" ++ prog.globalEnv).lookup "XXH64_endian_align" = none)
    (hce0 : enumConst? prog.tags "XXH64_endian_align" = none)
    (hcp0 : prog.fnProtos "XXH64_endian_align" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH64_endian_align" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "xxh_u8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))), (.typedef "XXH_alignment" (.int .u32))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0))
    (hen0 : enumConst? prog.tags "XXH_unaligned" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_XXH64" ++ prog.globalEnv).lookup "XXH_unaligned" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH64" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64 (ZSTD_XXH64_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_XXH64_copyState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH64_copyState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_copyState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_copyState.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "XXH64_state_t" (CTy.structTy "XXH64_state_s"))))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_copyState.retTy rv⌝

theorem ZSTD_XXH64_copyState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH64_copyState" ++ prog.globalEnv).lookup "XXH_memcpy" = none)
    (hce0 : enumConst? prog.tags "XXH_memcpy" = none)
    (hcp0 : prog.fnProtos "XXH_memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH64_copyState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_copyState (ZSTD_XXH64_copyState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH64_createState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH64_createState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_createState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_createState.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "XXH64_state_t" (CTy.structTy "XXH64_state_s"))))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_createState.retTy rv⌝

theorem ZSTD_XXH64_createState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH64_createState" ++ prog.globalEnv).lookup "XXH_malloc" = none)
    (hce0 : enumConst? prog.tags "XXH_malloc" = none)
    (hcp0 : prog.fnProtos "XXH_malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH64_createState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_createState (ZSTD_XXH64_createState_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_XXH64_freeState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH64_freeState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_freeState.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_freeState.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_freeState.retTy rv⌝

theorem ZSTD_XXH64_freeState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH64_freeState" ++ prog.globalEnv).lookup "XXH_free" = none)
    (hce0 : enumConst? prog.tags "XXH_free" = none)
    (hcp0 : prog.fnProtos "XXH_free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hen0 : enumConst? prog.tags "XXH_OK" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_XXH64_freeState" ++ prog.globalEnv).lookup "XXH_OK" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH64_freeState" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_freeState (ZSTD_XXH64_freeState_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_XXH64_hashFromCanonical`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `XXH_readBE64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH64_hashFromCanonical_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_hashFromCanonical.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_hashFromCanonical.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_hashFromCanonical.retTy rv⌝

theorem ZSTD_XXH64_hashFromCanonical_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_XXH64_hashFromCanonical" ++ prog.globalEnv).lookup "XXH_readBE64" = none)
    (hce0 : enumConst? prog.tags "XXH_readBE64" = none)
    (hcp0 : prog.fnProtos "XXH_readBE64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "XXH_readBE64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "xxh_u64" (.typedef "XXH64_hash_t" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_XXH64_hashFromCanonical" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH64_hashFromCanonical (ZSTD_XXH64_hashFromCanonical_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred2.Xxhash
