import Curl.Code.lib.«bufq.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/bufq.c`: bodies that call functions

`Curl_bufcp_free`, `Curl_bufq_cread`, `Curl_bufq_cwrite`, `Curl_bufq_free`, `Curl_bufq_init`,
`Curl_bufq_init2`, `Curl_bufq_initp`.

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

namespace Curl.Proof.Inferred2.LibBufq

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_bufcp_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `chunk_list_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_bufcp_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufcp_free.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufcp_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufcp_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64))

theorem Curl_bufcp_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufcp_free" ++ prog.globalEnv).lookup "chunk_list_free" = none)
    (hce0 : enumConst? prog.tags "chunk_list_free" = none)
    (hcp0 : prog.fnProtos "chunk_list_free" = some ((PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "chunk_list_free" (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "bufc_pool") "spare" = some (0, (.ptr (.structTy "buf_chunk"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bufc_pool") "spare_count" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "Curl_bufcp_free" Curl.Lib.Bufq.sourceTU_fn_Curl_bufcp_free (Curl_bufcp_free_inferred_spec prog.tags P0) := by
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

/-- `Curl_bufq_cread`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_read`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_bufq_cread_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cread.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cread.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cread.retTy rv⌝

theorem Curl_bufq_cread_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_cread" ++ prog.globalEnv).lookup "Curl_bufq_read" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_read" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_read" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_read" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_bufq_cread" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cread (Curl_bufq_cread_inferred_spec prog.tags P0) := by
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

/-- `Curl_bufq_cwrite`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_write`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_bufq_cwrite_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cwrite.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cwrite.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cwrite.retTy rv⌝

theorem Curl_bufq_cwrite_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_cwrite" ++ prog.globalEnv).lookup "Curl_bufq_write" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_write" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_write" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_write" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_bufq_cwrite" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_cwrite (Curl_bufq_cwrite_inferred_spec prog.tags P0) := by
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

/-- `Curl_bufq_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `chunk_list_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_bufq_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_free.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_free.retTy
  ghost := BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "buf_chunk")) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))] ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "buf_chunk")) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64))

theorem Curl_bufq_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_free" ++ prog.globalEnv).lookup "chunk_list_free" = none)
    (hce0 : enumConst? prog.tags "chunk_list_free" = none)
    (hcp0 : prog.fnProtos "chunk_list_free" = some ((PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "chunk_list_free" (PCMFnSpec.handed [(.ptr (.ptr (.structTy "buf_chunk")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "bufq") "head" = some (0, (.ptr (.structTy "buf_chunk"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bufq") "spare" = some (16, (.ptr (.structTy "buf_chunk"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "bufq") "tail" = some (8, (.ptr (.structTy "buf_chunk"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "bufq") "chunk_count" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "Curl_bufq_free" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_free (Curl_bufq_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_bufq_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufq_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_bufq_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null, Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init.retTy rv⌝

theorem Curl_bufq_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_init" ++ prog.globalEnv).lookup "bufq_init" = none)
    (hce0 : enumConst? prog.tags "bufq_init" = none)
    (hcp0 : prog.fnProtos "bufq_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufq_init" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_bufq_init" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init (Curl_bufq_init_inferred_spec prog.tags P0) := by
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

/-- `Curl_bufq_init2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufq_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_bufq_init2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init2.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init2.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null, Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init2.retTy rv⌝

theorem Curl_bufq_init2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_init2" ++ prog.globalEnv).lookup "bufq_init" = none)
    (hce0 : enumConst? prog.tags "bufq_init" = none)
    (hcp0 : prog.fnProtos "bufq_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufq_init" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_bufq_init2" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_init2 (Curl_bufq_init2_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_bufq_initp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bufq_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_bufq_initp_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_initp.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_initp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_initp.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1)

theorem Curl_bufq_initp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_bufq_initp" ++ prog.globalEnv).lookup "bufq_init" = none)
    (hce0 : enumConst? prog.tags "bufq_init" = none)
    (hcp0 : prog.fnProtos "bufq_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bufq_init" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.ptr (.structTy "bufc_pool")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "bufc_pool") "chunk_size" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "Curl_bufq_initp" Curl.Lib.Bufq.sourceTU_fn_Curl_bufq_initp (Curl_bufq_initp_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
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

end Curl.Proof.Inferred2.LibBufq
