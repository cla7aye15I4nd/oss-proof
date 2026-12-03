import Curl.Code.lib.«http.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/http.c`: bodies that call functions

`Curl_http_doing_pollset`, `Curl_http_setup_conn`, `checkprefixmax`, `checkprotoprefix`,
`cr_exp100_done`, `follow_switch_get`, `http_exp100_continue`, `http_exp100_is_selected`,
`http_on_1xx_response`, `http_write_header`, `unfold_header`.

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

namespace Curl.Proof.Inferred2.LibHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_http_doing_pollset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_pollset_change`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_http_doing_pollset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_Curl_http_doing_pollset.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_Curl_http_doing_pollset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_Curl_http_doing_pollset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1)

theorem Curl_http_doing_pollset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_http_doing_pollset" ++ prog.globalEnv).lookup "Curl_pollset_change" = none)
    (hce0 : enumConst? prog.tags "Curl_pollset_change" = none)
    (hcp0 : prog.fnProtos "Curl_pollset_change" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pollset_change" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "Curl_http_doing_pollset" Curl.Lib.Http.sourceTU_fn_Curl_http_doing_pollset (Curl_http_doing_pollset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, gc0⟩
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

/-- `Curl_http_setup_conn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_may_http3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_http_setup_conn_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_Curl_http_setup_conn.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_Curl_http_setup_conn.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 2601 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2601) g.2.2.2.2.1 (.typedef "http_majors" (.int .u8)) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_Curl_http_setup_conn.retTy rv⌝

theorem Curl_http_setup_conn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_http_setup_conn" ++ prog.globalEnv).lookup "Curl_conn_may_http3" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_may_http3" = none)
    (hcp0 : prog.fnProtos "Curl_conn_may_http3" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_may_http3" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "http_neg" = some (808, (.structTy "http_negotiation")))
    (hfl2 : fieldLayout? prog.tags (.structTy "http_negotiation") "wanted" = some (1, (.typedef "http_majors" (.int .u8))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "Curl_http_setup_conn" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_http_setup_conn" Curl.Lib.Http.sourceTU_fn_Curl_http_setup_conn (Curl_http_setup_conn_inferred_spec prog.tags P0) := by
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

/-- `checkprefixmax`: footprint inferred by `pcm_infer_fn`.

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
def checkprefixmax_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_checkprefixmax.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_checkprefixmax.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_checkprefixmax.retTy rv⌝

theorem checkprefixmax_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "checkprefixmax" ++ prog.globalEnv).lookup "curl_strnequal" = none)
    (hce0 : enumConst? prog.tags "curl_strnequal" = none)
    (hcp0 : prog.fnProtos "curl_strnequal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_strnequal" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "checkprefixmax" Curl.Lib.Http.sourceTU_fn_checkprefixmax (checkprefixmax_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0, gc1⟩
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

/-- `checkprotoprefix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `checkrtspprefix`, `checkhttpprefix`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def checkprotoprefix_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_checkprotoprefix.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_checkprotoprefix.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "Curl_scheme"))) (.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.2.1 (.typedef "curl_prot_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_checkprotoprefix.retTy rv⌝

theorem checkprotoprefix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "checkprotoprefix" ++ prog.globalEnv).lookup "checkrtspprefix" = none)
    (hce0 : enumConst? prog.tags "checkrtspprefix" = none)
    (hcp0 : prog.fnProtos "checkrtspprefix" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "checkrtspprefix" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "checkprotoprefix" ++ prog.globalEnv).lookup "checkhttpprefix" = none)
    (hce1 : enumConst? prog.tags "checkhttpprefix" = none)
    (hcp1 : prog.fnProtos "checkhttpprefix" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "checkhttpprefix" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "statusline" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "scheme" = some (64, (.ptr (.const_ (.structTy "Curl_scheme")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_scheme") "protocol" = some (16, (.typedef "curl_prot_t" (.typedef "curl_off_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "checkprotoprefix" Curl.Lib.Http.sourceTU_fn_checkprotoprefix (checkprotoprefix_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, q, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_exp100_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_expire_clear`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_exp100_done_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_cr_exp100_done.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_cr_exp100_done.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 48) (.enumTy "expect100" true) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_cr_exp100_done.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 48) (.enumTy "expect100" true)

theorem cr_exp100_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_exp100_done" ++ prog.globalEnv).lookup "Curl_expire_clear" = none)
    (hce0 : enumConst? prog.tags "Curl_expire_clear" = none)
    (hcp0 : prog.fnProtos "Curl_expire_clear" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_expire_clear" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_exp100_ctx") "state" = some (48, (.enumTy "expect100" true)))
    (hen0 : enumConst? prog.tags "EXP100_FAILED" = some 3)
    (hgl0 : (prog.fnStatics "cr_exp100_done" ++ prog.globalEnv).lookup "EXP100_FAILED" = none)
    (hen1 : enumConst? prog.tags "EXPIRE_100_TIMEOUT" = some 0)
    (hgl1 : (prog.fnStatics "cr_exp100_done" ++ prog.globalEnv).lookup "EXPIRE_100_TIMEOUT" = none)
    (hen2 : enumConst? prog.tags "EXP100_SEND_DATA" = some 0)
    (hgl2 : (prog.fnStatics "cr_exp100_done" ++ prog.globalEnv).lookup "EXP100_SEND_DATA" = none) :
    PCMBodyValid prog cfg ext n "cr_exp100_done" Curl.Lib.Http.sourceTU_fn_cr_exp100_done (cr_exp100_done_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `follow_switch_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `http_switch_to_get`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def follow_switch_get_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_follow_switch_get.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_follow_switch_get.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 32 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2888 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1295) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2687) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2888) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (Int.ofNat 301))] ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (Int.ofNat 302))] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (Int.ofNat 303))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_follow_switch_get.retTy rv⌝

theorem follow_switch_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "follow_switch_get" ++ prog.globalEnv).lookup "http_switch_to_get" = none)
    (hce0 : enumConst? prog.tags "http_switch_to_get" = none)
    (hcp0 : prog.fnProtos "http_switch_to_get" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "http_switch_to_get" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "info" = some (2704, (.structTy "PureInfo")))
    (hfl1 : fieldLayout? prog.tags (.structTy "PureInfo") "httpcode" = some (184, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl3 : fieldLayout? prog.tags (.structTy "UrlState") "httpreq" = some (895, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl5 : fieldLayout? prog.tags (.structTy "UserDefined") "post301" = some (927, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl6 : fieldLayout? prog.tags (.structTy "UserDefined") "post302" = some (927, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl7 : fieldLayout? prog.tags (.structTy "UserDefined") "post303" = some (927, (.bitField (.typedef "curl_bit" (.int .u32)) 1 3)))
    (hen0 : enumConst? prog.tags "HTTPREQ_POST" = some 1)
    (hgl0 : (prog.fnStatics "follow_switch_get" ++ prog.globalEnv).lookup "HTTPREQ_POST" = none)
    (hen1 : enumConst? prog.tags "HTTPREQ_POST_FORM" = some 2)
    (hgl1 : (prog.fnStatics "follow_switch_get" ++ prog.globalEnv).lookup "HTTPREQ_POST_FORM" = none)
    (hen2 : enumConst? prog.tags "HTTPREQ_POST_MIME" = some 3)
    (hgl2 : (prog.fnStatics "follow_switch_get" ++ prog.globalEnv).lookup "HTTPREQ_POST_MIME" = none) :
    PCMBodyValid prog cfg ext n "follow_switch_get" Curl.Lib.Http.sourceTU_fn_follow_switch_get (follow_switch_get_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `http_exp100_continue`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_expire_clear`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def http_exp100_continue_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_http_exp100_continue.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_http_exp100_continue.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) (.enumTy "expect100" true) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_http_exp100_continue.retTy rv⌝

theorem http_exp100_continue_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "http_exp100_continue" ++ prog.globalEnv).lookup "Curl_expire_clear" = none)
    (hce0 : enumConst? prog.tags "Curl_expire_clear" = none)
    (hcp0 : prog.fnProtos "Curl_expire_clear" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_expire_clear" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "expire_id" (.int .u32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_exp100_ctx") "state" = some (48, (.enumTy "expect100" true)))
    (hen0 : enumConst? prog.tags "EXP100_SEND_DATA" = some 0)
    (hgl0 : (prog.fnStatics "http_exp100_continue" ++ prog.globalEnv).lookup "EXP100_SEND_DATA" = none)
    (hen1 : enumConst? prog.tags "EXPIRE_100_TIMEOUT" = some 0)
    (hgl1 : (prog.fnStatics "http_exp100_continue" ++ prog.globalEnv).lookup "EXPIRE_100_TIMEOUT" = none) :
    PCMBodyValid prog cfg ext n "http_exp100_continue" Curl.Lib.Http.sourceTU_fn_http_exp100_continue (http_exp100_continue_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, gc0⟩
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

/-- `http_exp100_is_selected`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_creader_get_by_type`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def http_exp100_is_selected_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_http_exp100_is_selected.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_http_exp100_is_selected.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_http_exp100_is_selected.retTy rv⌝

theorem http_exp100_is_selected_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "http_exp100_is_selected" ++ prog.globalEnv).lookup "Curl_creader_get_by_type" = none)
    (hce0 : enumConst? prog.tags "Curl_creader_get_by_type" = none)
    (hcp0 : prog.fnProtos "Curl_creader_get_by_type" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "Curl_crtype")))] false (.ptr (.structTy "Curl_creader")) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "Curl_crtype")))] false (.ptr (.structTy "Curl_creader")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "Curl_crtype")))] false (.ptr (.structTy "Curl_creader")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_creader_get_by_type" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "Curl_crtype")))] false (.ptr (.structTy "Curl_creader")) P0))
    (hgv1 : (prog.fnStatics "http_exp100_is_selected" ++ prog.globalEnv).lookup "cr_exp100" = some (b1, (.const_ (.structTy "Curl_crtype")))) :
    PCMBodyValid prog cfg ext n "http_exp100_is_selected" Curl.Lib.Http.sourceTU_fn_http_exp100_is_selected (http_exp100_is_selected_inferred_spec prog.tags b1 P0) := by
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

/-- `http_on_1xx_response`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `http_exp100_got100`, `http_on_101_upgrade`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def http_on_1xx_response_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_http_on_1xx_response.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_http_on_1xx_response.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 361 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 204) (.int .i32) ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 361) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_http_on_1xx_response.retTy rv⌝

theorem http_on_1xx_response_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "http_on_1xx_response" ++ prog.globalEnv).lookup "http_exp100_got100" = none)
    (hce0 : enumConst? prog.tags "http_exp100_got100" = none)
    (hcp0 : prog.fnProtos "http_exp100_got100" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "http_exp100_got100" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hcl1 : (prog.fnStatics "http_on_1xx_response" ++ prog.globalEnv).lookup "http_on_101_upgrade" = none)
    (hce1 : enumConst? prog.tags "http_on_101_upgrade" = none)
    (hcp1 : prog.fnProtos "http_on_101_upgrade" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "http_on_101_upgrade" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "header" = some (225, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "SingleRequest") "headerline" = some (68, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "SingleRequest") "httpcode" = some (72, (.int .i32)))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "http_on_1xx_response" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "http_on_1xx_response" Curl.Lib.Http.sourceTU_fn_http_on_1xx_response (http_on_1xx_response_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, q, v2, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `http_write_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_debug`, `Curl_client_write`, `Curl_bump_headersize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def http_write_header_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_http_write_header.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_http_write_header.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × BitVec 32 × G0 × G1 × G2 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 208 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.int .u32) ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then      (BitVec.ofInt 32 ((BitVec.ofInt 32 1).toInt * 2 ^ (BitVec.ofInt 32 2).toInt.toNat)).toInt     else (↑(BitVec.ofInt 32 ((BitVec.ofInt 32 1).toInt * 2 ^ (BitVec.ofInt 32 2).toInt.toNat)).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *         2 ^          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)).toNat)).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *           2 ^            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt             else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)).toNat)).toNat :       Int))),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then      (BitVec.ofInt 32 ((BitVec.ofInt 32 1).toInt * 2 ^ (BitVec.ofInt 32 2).toInt.toNat)).toInt     else (↑(BitVec.ofInt 32 ((BitVec.ofInt 32 1).toInt * 2 ^ (BitVec.ofInt 32 2).toInt.toNat)).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_http_write_header.retTy rv⌝

theorem http_write_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "http_write_header" ++ prog.globalEnv).lookup "Curl_debug" = none)
    (hce0 : enumConst? prog.tags "Curl_debug" = none)
    (hcp0 : prog.fnProtos "Curl_debug" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_infotype" (.int .u32)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_infotype" (.int .u32)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_infotype" (.int .u32)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_debug" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_infotype" (.int .u32)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "http_write_header" ++ prog.globalEnv).lookup "Curl_client_write" = none)
    (hce1 : enumConst? prog.tags "Curl_client_write" = none)
    (hcp1 : prog.fnProtos "Curl_client_write" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_client_write" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "http_write_header" ++ prog.globalEnv).lookup "Curl_bump_headersize" = none)
    (hce2 : enumConst? prog.tags "Curl_bump_headersize" = none)
    (hcp2 : prog.fnProtos "Curl_bump_headersize" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_bump_headersize" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "httpcode" = some (72, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "SingleRequest") "deductheadercount" = some (64, (.int .u32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "SingleRequest") "headerbytecount" = some (56, (.int .u32)))
    (hen0 : enumConst? prog.tags "CURLINFO_HEADER_IN" = some 1)
    (hgl0 : (prog.fnStatics "http_write_header" ++ prog.globalEnv).lookup "CURLINFO_HEADER_IN" = none) :
    PCMBodyValid prog cfg ext n "http_write_header" Curl.Lib.Http.sourceTU_fn_http_write_header (http_write_header_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v2, v0, gc0, gc1, gc2, gc3⟩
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

/-- `unfold_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_http_to_fold`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def unfold_header_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_unfold_header.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_unfold_header.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2690 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 2690) (.int .u8) (.int .u8 g.2.2.1) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1792 + 32) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_unfold_header.retTy rv⌝

theorem unfold_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "unfold_header" ++ prog.globalEnv).lookup "Curl_http_to_fold" = none)
    (hce0 : enumConst? prog.tags "Curl_http_to_fold" = none)
    (hcp0 : prog.fnProtos "Curl_http_to_fold" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_http_to_fold" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "headerb" = some (32, (.structTy "dynbuf")))
    (hfl2 : fieldLayout? prog.tags (.structTy "UrlState") "leading_unfold" = some (898, (.bitField (.typedef "curl_bit" (.int .u32)) 1 5))) :
    PCMBodyValid prog cfg ext n "unfold_header" Curl.Lib.Http.sourceTU_fn_unfold_header (unfold_header_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibHttp
