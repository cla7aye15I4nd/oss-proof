import Curl.Code.lib.curlx.«strparse.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curlx/strparse.c`: bodies that call functions

`curlx_str_casecompare2`, `curlx_str_hex`, `curlx_str_number`, `curlx_str_numblanks`,
`curlx_str_octal`, `curlx_str_singlespace`, `curlx_str_word`.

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

namespace Curl.Proof.Inferred2.LibCurlxStrparse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_str_casecompare2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curl_strnequal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_casecompare2_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_casecompare2.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_casecompare2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_casecompare2.retTy rv⌝

theorem curlx_str_casecompare2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_casecompare2" ++ prog.globalEnv).lookup "curl_strnequal" = none)
    (hce0 : enumConst? prog.tags "curl_strnequal" = none)
    (hcp0 : prog.fnProtos "curl_strnequal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_strnequal" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_str") "len" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_str") "str" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "curlx_str_casecompare2" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_casecompare2 (curlx_str_casecompare2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v1, v0, gc0⟩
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

/-- `curlx_str_hex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `str_num_base`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_hex_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_hex.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_hex.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 16)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_hex.retTy rv⌝

theorem curlx_str_hex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_hex" ++ prog.globalEnv).lookup "str_num_base" = none)
    (hce0 : enumConst? prog.tags "str_num_base" = none)
    (hcp0 : prog.fnProtos "str_num_base" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "str_num_base" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "curlx_str_hex" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_hex (curlx_str_hex_inferred_spec prog.tags P0) := by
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

/-- `curlx_str_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `str_num_base`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_number_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_number.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_number.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 10)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_number.retTy rv⌝

theorem curlx_str_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_number" ++ prog.globalEnv).lookup "str_num_base" = none)
    (hce0 : enumConst? prog.tags "str_num_base" = none)
    (hcp0 : prog.fnProtos "str_num_base" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "str_num_base" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "curlx_str_number" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_number (curlx_str_number_inferred_spec prog.tags P0) := by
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

/-- `curlx_str_numblanks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_str_passblanks`, `curlx_str_number`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_numblanks_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_numblanks.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_numblanks.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i64 (BitVec.ofInt IntKind.i64.bits 9223372036854775807)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_numblanks.retTy rv⌝

theorem curlx_str_numblanks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_numblanks" ++ prog.globalEnv).lookup "curlx_str_passblanks" = none)
    (hce0 : enumConst? prog.tags "curlx_str_passblanks" = none)
    (hcp0 : prog.fnProtos "curlx_str_passblanks" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_str_passblanks" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8))))] false .void P0))
    (hcl1 : (prog.fnStatics "curlx_str_numblanks" ++ prog.globalEnv).lookup "curlx_str_number" = none)
    (hce1 : enumConst? prog.tags "curlx_str_number" = none)
    (hcp1 : prog.fnProtos "curlx_str_number" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "curlx_str_number" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "curlx_str_numblanks" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_numblanks (curlx_str_numblanks_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `curlx_str_octal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `str_num_base`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_octal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_octal.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_octal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_octal.retTy rv⌝

theorem curlx_str_octal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_octal" ++ prog.globalEnv).lookup "str_num_base" = none)
    (hce0 : enumConst? prog.tags "str_num_base" = none)
    (hcp0 : prog.fnProtos "str_num_base" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "str_num_base" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.typedef "curl_off_t" (.int .i64))), (.typedef "curl_off_t" (.int .i64)), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "curlx_str_octal" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_octal (curlx_str_octal_inferred_spec prog.tags P0) := by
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

/-- `curlx_str_singlespace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_str_single`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_singlespace_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_singlespace.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_singlespace.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.i8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_singlespace.retTy rv⌝

theorem curlx_str_singlespace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_singlespace" ++ prog.globalEnv).lookup "curlx_str_single" = none)
    (hce0 : enumConst? prog.tags "curlx_str_single" = none)
    (hcp0 : prog.fnProtos "curlx_str_single" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_str_single" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "curlx_str_singlespace" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_singlespace (curlx_str_singlespace_inferred_spec prog.tags P0) := by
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

/-- `curlx_str_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_str_until`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_str_word_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_word.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_word.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.i8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_word.retTy rv⌝

theorem curlx_str_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_str_word" ++ prog.globalEnv).lookup "curlx_str_until" = none)
    (hce0 : enumConst? prog.tags "curlx_str_until" = none)
    (hcp0 : prog.fnProtos "curlx_str_until" = some ((PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.structTy "Curl_str")), (.const_ (.typedef "size_t" (.int .u64))), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.structTy "Curl_str")), (.const_ (.typedef "size_t" (.int .u64))), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.structTy "Curl_str")), (.const_ (.typedef "size_t" (.int .u64))), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_str_until" (PCMFnSpec.handed [(.ptr (.ptr (.const_ (.int .i8)))), (.ptr (.structTy "Curl_str")), (.const_ (.typedef "size_t" (.int .u64))), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "curlx_str_word" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_word (curlx_str_word_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibCurlxStrparse
