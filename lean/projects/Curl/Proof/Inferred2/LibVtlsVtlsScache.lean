import Curl.Code.lib.vtls.«vtls_scache.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/vtls/vtls_scache.c`: bodies that call functions

`Curl_ssl_peer_key_make`, `Curl_ssl_scache_return`, `Curl_ssl_session_create`,
`Curl_ssl_session_destroy`.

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

namespace Curl.Proof.Inferred2.LibVtlsVtlsScache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_peer_key_make`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssl_peer_key_build`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_ssl_peer_key_make_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_peer_key_make.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_peer_key_make.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_peer_key_make.retTy rv⌝

theorem Curl_ssl_peer_key_make_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_ssl_peer_key_make" ++ prog.globalEnv).lookup "ssl_peer_key_build" = none)
    (hce0 : enumConst? prog.tags "ssl_peer_key_build" = none)
    (hcp0 : prog.fnProtos "ssl_peer_key_build" = some ((PCMFnSpec.handed [(.ptr (.structTy "ssl_filter_config")), (.ptr (.const_ (.structTy "ssl_peer"))), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ssl_filter_config")), (.ptr (.const_ (.structTy "ssl_peer"))), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ssl_filter_config")), (.ptr (.const_ (.structTy "ssl_peer"))), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssl_peer_key_build" (PCMFnSpec.handed [(.ptr (.structTy "ssl_filter_config")), (.ptr (.const_ (.structTy "ssl_peer"))), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_ssl_peer_key_make" Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_peer_key_make (Curl_ssl_peer_key_make_inferred_spec prog.tags P0) := by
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

/-- `Curl_ssl_scache_return`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_ssl_scache_put`, `Curl_ssl_session_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_ssl_scache_return_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_scache_return.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_scache_return.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_scache_return.retTy rv⌝

theorem Curl_ssl_scache_return_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_ssl_scache_return" ++ prog.globalEnv).lookup "Curl_ssl_scache_put" = none)
    (hce0 : enumConst? prog.tags "Curl_ssl_scache_put" = none)
    (hcp0 : prog.fnProtos "Curl_ssl_scache_put" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.ptr (.structTy "Curl_ssl_session"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.ptr (.structTy "Curl_ssl_session"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.ptr (.structTy "Curl_ssl_session"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_ssl_scache_put" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.ptr (.structTy "Curl_ssl_session"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "Curl_ssl_scache_return" ++ prog.globalEnv).lookup "Curl_ssl_session_destroy" = none)
    (hce1 : enumConst? prog.tags "Curl_ssl_session_destroy" = none)
    (hcp1 : prog.fnProtos "Curl_ssl_session_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_ssl_session"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_ssl_session"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_ssl_session"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_ssl_session_destroy" (PCMFnSpec.handed [(.ptr (.structTy "Curl_ssl_session"))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_ssl_session") "ietf_tls_id" = some (24, (.int .i32))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_scache_return" Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_scache_return (Curl_ssl_scache_return_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0, gc1⟩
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

/-- `Curl_ssl_session_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_ssl_session_create2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_ssl_session_create_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_create.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_create.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_create.retTy rv⌝

theorem Curl_ssl_session_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_ssl_session_create" ++ prog.globalEnv).lookup "Curl_ssl_session_create2" = none)
    (hce0 : enumConst? prog.tags "Curl_ssl_session_create2" = none)
    (hcp0 : prog.fnProtos "Curl_ssl_session_create2" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "curl_off_t" (.int .i64)), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.structTy "Curl_ssl_session")))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "curl_off_t" (.int .i64)), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.structTy "Curl_ssl_session")))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "curl_off_t" (.int .i64)), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.structTy "Curl_ssl_session")))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_ssl_session_create2" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "curl_off_t" (.int .i64)), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.structTy "Curl_ssl_session")))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_ssl_session_create" Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_create (Curl_ssl_session_create_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, _x5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha3
  subst _ha6
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_session_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_node_llist`, `cf_ssl_scache_session_ldestroy`, `Curl_node_remove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_ssl_session_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_destroy.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_destroy.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64) : Int))] ∗
    P1 g.2.2.2.1 [Val.null, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_destroy.retTy rv⌝

theorem Curl_ssl_session_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_ssl_session_destroy" ++ prog.globalEnv).lookup "Curl_node_llist" = none)
    (hce0 : enumConst? prog.tags "Curl_node_llist" = none)
    (hcp0 : prog.fnProtos "Curl_node_llist" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist_node")))] false (.ptr (.structTy "Curl_llist")) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist_node")))] false (.ptr (.structTy "Curl_llist")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist_node")))] false (.ptr (.structTy "Curl_llist")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_node_llist" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist_node")))] false (.ptr (.structTy "Curl_llist")) P0))
    (hcl1 : (prog.fnStatics "Curl_ssl_session_destroy" ++ prog.globalEnv).lookup "cf_ssl_scache_session_ldestroy" = none)
    (hce1 : enumConst? prog.tags "cf_ssl_scache_session_ldestroy" = none)
    (hcp1 : prog.fnProtos "cf_ssl_scache_session_ldestroy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "cf_ssl_scache_session_ldestroy" (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "Curl_ssl_session_destroy" ++ prog.globalEnv).lookup "Curl_node_remove" = none)
    (hce2 : enumConst? prog.tags "Curl_node_remove" = none)
    (hcp2 : prog.fnProtos "Curl_node_remove" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_llist_node"))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_llist_node"))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_llist_node"))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_node_remove" (PCMFnSpec.handed [(.ptr (.structTy "Curl_llist_node"))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_ssl_session") "list" = some (64, (.structTy "Curl_llist_node"))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_session_destroy" Curl.LibVtls.VtlsScache.sourceTU_fn_Curl_ssl_session_destroy (Curl_ssl_session_destroy_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibVtlsVtlsScache
