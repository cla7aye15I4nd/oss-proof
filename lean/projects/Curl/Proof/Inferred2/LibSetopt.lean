import Curl.Code.lib.«setopt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/setopt.c`: bodies that call functions

`cookiefile`, `setopt_cptr_net`.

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

namespace Curl.Proof.Inferred2.LibSetopt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cookiefile`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `strlen`, `curl_slist_append`, `curl_slist_free_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cookiefile_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_cookiefile.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_cookiefile.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 2512 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 2512) (.ptr (.structTy "curl_slist")) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [g.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_cookiefile.retTy rv⌝

theorem cookiefile_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "strlen" = none)
    (hce0 : enumConst? prog.tags "strlen" = none)
    (hcp0 : prog.fnProtos "strlen" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "strlen" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0))
    (hcl1 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "curl_slist_append" = none)
    (hce1 : enumConst? prog.tags "curl_slist_append" = none)
    (hcp1 : prog.fnProtos "curl_slist_append" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_slist")), (.ptr (.const_ (.int .i8)))] false (.ptr (.structTy "curl_slist")) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist")), (.ptr (.const_ (.int .i8)))] false (.ptr (.structTy "curl_slist")) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist")), (.ptr (.const_ (.int .i8)))] false (.ptr (.structTy "curl_slist")) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "curl_slist_append" (PCMFnSpec.handed [(.ptr (.structTy "curl_slist")), (.ptr (.const_ (.int .i8)))] false (.ptr (.structTy "curl_slist")) P1))
    (hcl2 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "curl_slist_free_all" = none)
    (hce2 : enumConst? prog.tags "curl_slist_free_all" = none)
    (hcp2 : prog.fnProtos "curl_slist_free_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "curl_slist_free_all" (PCMFnSpec.handed [(.ptr (.structTy "curl_slist"))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "cookielist" = some (720, (.ptr (.structTy "curl_slist"))))
    (hen0 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl0 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl1 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen2 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl2 : (prog.fnStatics "cookiefile" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cookiefile" Curl.Lib.Setopt.sourceTU_fn_cookiefile (cookiefile_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0, gc1, gc2⟩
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

/-- `setopt_cptr_net`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `setstropt_interface`, `Curl_setstropt`, `Curl_u8_strset_get`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def setopt_cptr_net_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_setopt_cptr_net.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_setopt_cptr_net.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 8 × G0 × G1 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 1294 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1294) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 55).toInt else (↑(BitVec.ofInt 32 55).toNat : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 57).toInt else (↑(BitVec.ofInt 32 57).toNat : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 368 + 600) : Int)),  Val.int IntKind.u8   (BitVec.ofInt IntKind.u8.bits    (if IntKind.i32.signed = true then (BitVec.ofInt 32 57).toInt else (↑(BitVec.ofInt 32 57).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_setopt_cptr_net.retTy rv⌝

theorem setopt_cptr_net_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "setstropt_interface" = none)
    (hce0 : enumConst? prog.tags "setstropt_interface" = none)
    (hcp0 : prog.fnProtos "setstropt_interface" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.int .i8))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.int .i8))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.int .i8))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "setstropt_interface" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.int .i8))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "Curl_setstropt" = none)
    (hce1 : enumConst? prog.tags "Curl_setstropt" = none)
    (hcp1 : prog.fnProtos "Curl_setstropt" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.enumTy "dupstring" true), (.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.enumTy "dupstring" true), (.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.enumTy "dupstring" true), (.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_setstropt" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.enumTy "dupstring" true), (.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "Curl_u8_strset_get" = none)
    (hce2 : enumConst? prog.tags "Curl_u8_strset_get" = none)
    (hcp2 : prog.fnProtos "Curl_u8_strset_get" = some ((PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.ptr (.const_ (.int .i8))) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.ptr (.const_ (.int .i8))) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.ptr (.const_ (.int .i8))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_u8_strset_get" (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.ptr (.const_ (.int .i8))) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UserDefined") "abstract_unix_socket" = some (926, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "UserDefined") "doh" = some (926, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl3 : fieldLayout? prog.tags (.structTy "UserDefined") "strings" = some (600, (.structTy "u8_strset")))
    (hen0 : enumConst? prog.tags "STRING_UNIX_SOCKET_PATH" = some 55)
    (hgl0 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "STRING_UNIX_SOCKET_PATH" = none)
    (hen1 : enumConst? prog.tags "STRING_DOH" = some 57)
    (hgl1 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "STRING_DOH" = none)
    (hen2 : enumConst? prog.tags "CURLE_UNKNOWN_OPTION" = some 48)
    (hgl2 : (prog.fnStatics "setopt_cptr_net" ++ prog.globalEnv).lookup "CURLE_UNKNOWN_OPTION" = none) :
    PCMBodyValid prog cfg ext n "setopt_cptr_net" Curl.Lib.Setopt.sourceTU_fn_setopt_cptr_net (setopt_cptr_net_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Curl.Proof.Inferred2.LibSetopt
