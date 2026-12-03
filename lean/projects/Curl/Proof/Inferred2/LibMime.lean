import Curl.Code.lib.«mime.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/mime.c`: bodies that call functions

`Curl_mime_prepare_headers`, `content_type_match`, `cr_mime_close`, `cr_mime_init`,
`curl_mime_headers`, `curl_mime_subparts`, `mime_rewind`.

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

namespace Curl.Proof.Inferred2.LibMime

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_mime_prepare_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mime_prepare_headers`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_mime_prepare_headers_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_Curl_mime_prepare_headers.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_Curl_mime_prepare_headers.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int (if True then IntKind.u32 else IntKind.i32) g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_Curl_mime_prepare_headers.retTy rv⌝

theorem Curl_mime_prepare_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_mime_prepare_headers" ++ prog.globalEnv).lookup "mime_prepare_headers" = none)
    (hce0 : enumConst? prog.tags "mime_prepare_headers" = none)
    (hcp0 : prog.fnProtos "mime_prepare_headers" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.enumTy "mimestrategy" true), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.enumTy "mimestrategy" true), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.enumTy "mimestrategy" true), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mime_prepare_headers" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.enumTy "mimestrategy" true), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_mime_prepare_headers" Curl.Lib.Mime.sourceTU_fn_Curl_mime_prepare_headers (Curl_mime_prepare_headers_inferred_spec prog.tags P0) := by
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

/-- `content_type_match`: footprint inferred by `pcm_infer_fn`.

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
No specification is known here for `curl_strnequal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def content_type_match_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_content_type_match.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_content_type_match.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BlockMeta × List UInt8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (g.2.2.2.2.1.toNat < g.2.2.2.2.2.2.2.1.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_content_type_match.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1

theorem content_type_match_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "content_type_match" ++ prog.globalEnv).lookup "curl_strnequal" = none)
    (hce0 : enumConst? prog.tags "curl_strnequal" = none)
    (hcp0 : prog.fnProtos "curl_strnequal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_strnequal" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "content_type_match" Curl.Lib.Mime.sourceTU_fn_content_type_match (content_type_match_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, bi0, bs0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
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

/-- `cr_mime_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_mime_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cr_mime_close.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cr_mime_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 64) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cr_mime_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_mime_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_mime_close" ++ prog.globalEnv).lookup "Curl_bufq_free" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_free" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_free" (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "tmpbuf" = some (64, (.structTy "bufq"))) :
    PCMBodyValid prog cfg ext n "cr_mime_close" Curl.Lib.Mime.sourceTU_fn_cr_mime_close (cr_mime_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_mime_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_mime_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cr_mime_init.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cr_mime_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) (.typedef "curl_off_t" (.int .i64)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 64) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *     2 ^      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)).toNat))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cr_mime_init.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) (.typedef "curl_off_t" (.int .i64))

theorem cr_mime_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_mime_init" ++ prog.globalEnv).lookup "Curl_bufq_init2" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_init2" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_init2" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_init2" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "total_len" = some (40, (.typedef "curl_off_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "read_len" = some (48, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "tmpbuf" = some (64, (.structTy "bufq")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_mime_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_mime_init" Curl.Lib.Mime.sourceTU_fn_cr_mime_init (cr_mime_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_mime_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curl_slist_free_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_mime_headers_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_curl_mime_headers.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_curl_mime_headers.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.ptr (.structTy "curl_slist")) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_curl_mime_headers.retTy rv⌝

theorem curl_mime_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_mime_headers" ++ prog.globalEnv).lookup "curl_slist_free_all" = none)
    (hce0 : enumConst? prog.tags "curl_slist_free_all" = none)
    (hcp0 : prog.fnProtos "curl_slist_free_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_slist_free_all" (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_mimepart") "flags" = some (20, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_mimepart") "userheaders" = some (80, (.ptr (.structTy "curl_slist"))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "curl_mime_headers" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "curl_mime_headers" Curl.Lib.Mime.sourceTU_fn_curl_mime_headers (curl_mime_headers_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_mime_subparts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_mime_set_subparts`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_mime_subparts_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_curl_mime_subparts.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_curl_mime_subparts.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_curl_mime_subparts.retTy rv⌝

theorem curl_mime_subparts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_mime_subparts" ++ prog.globalEnv).lookup "Curl_mime_set_subparts" = none)
    (hce0 : enumConst? prog.tags "Curl_mime_set_subparts" = none)
    (hcp0 : prog.fnProtos "Curl_mime_set_subparts" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_mimepart")), (.ptr (.structTy "curl_mime")), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_mimepart")), (.ptr (.structTy "curl_mime")), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_mimepart")), (.ptr (.structTy "curl_mime")), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_mime_set_subparts" (PCMFnSpec.handed [(.ptr (.structTy "curl_mimepart")), (.ptr (.structTy "curl_mime")), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "curl_mime_subparts" Curl.Lib.Mime.sourceTU_fn_curl_mime_subparts (curl_mime_subparts_inferred_spec prog.tags P0) := by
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

/-- `mime_rewind`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mime_part_rewind`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mime_rewind_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_mime_rewind.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_mime_rewind.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_mime_rewind.retTy rv⌝

theorem mime_rewind_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mime_rewind" ++ prog.globalEnv).lookup "mime_part_rewind" = none)
    (hce0 : enumConst? prog.tags "mime_part_rewind" = none)
    (hcp0 : prog.fnProtos "mime_part_rewind" = some ((PCMFnSpec.handed [(.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mime_part_rewind" (PCMFnSpec.handed [(.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart")))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "mime_rewind" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_SEND_FAIL_REWIND" = some 65)
    (hgl1 : (prog.fnStatics "mime_rewind" ++ prog.globalEnv).lookup "CURLE_SEND_FAIL_REWIND" = none) :
    PCMBodyValid prog cfg ext n "mime_rewind" Curl.Lib.Mime.sourceTU_fn_mime_rewind (mime_rewind_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibMime
