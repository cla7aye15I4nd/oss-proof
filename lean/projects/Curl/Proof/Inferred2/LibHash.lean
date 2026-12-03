import Curl.Code.lib.«hash.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/hash.c`: bodies that call functions

`Curl_hash_add`, `compare_bytes`, `hash_str`.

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

namespace Curl.Proof.Inferred2.LibHash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_hash_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_hash_add2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_hash_add_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_Curl_hash_add.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_Curl_hash_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_Curl_hash_add.retTy rv⌝

theorem Curl_hash_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_hash_add" ++ prog.globalEnv).lookup "Curl_hash_add2" = none)
    (hce0 : enumConst? prog.tags "Curl_hash_add2" = none)
    (hcp0 : prog.fnProtos "Curl_hash_add2" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_hash")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "Curl_hash_elem_dtor" (.fnPtr .void [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "Curl_hash_elem_dtor" (.fnPtr .void [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "Curl_hash_elem_dtor" (.fnPtr .void [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_hash_add2" (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "Curl_hash_elem_dtor" (.fnPtr .void [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "Curl_hash_add" Curl.Lib.Hash.sourceTU_fn_Curl_hash_add (Curl_hash_add_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `compare_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def compare_bytes_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_compare_bytes.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_compare_bytes.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_compare_bytes.retTy rv⌝

theorem compare_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "compare_bytes" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "compare_bytes" Curl.Lib.Hash.sourceTU_fn_compare_bytes (compare_bytes_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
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

/-- `hash_str`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hash_str_seeded`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hash_str_inferred_spec (tags : TypeEnv) (b3 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Hash.sourceTU_fn_hash_str.params.map (·.ty)
  retTy := Curl.Lib.Hash.sourceTU_fn_hash_str.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Hash.sourceTU_fn_hash_str.retTy rv⌝ ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1)

theorem hash_str_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "hash_str" ++ prog.globalEnv).lookup "hash_str_seeded" = none)
    (hce0 : enumConst? prog.tags "hash_str_seeded" = none)
    (hcp0 : prog.fnProtos "hash_str_seeded" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hash_str_seeded" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hgv3 : (prog.fnStatics "hash_str" ++ prog.globalEnv).lookup "hash_seed" = some (b3, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "hash_str" Curl.Lib.Hash.sourceTU_fn_hash_str (hash_str_inferred_spec prog.tags b3 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0, gc0⟩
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

end Curl.Proof.Inferred2.LibHash
