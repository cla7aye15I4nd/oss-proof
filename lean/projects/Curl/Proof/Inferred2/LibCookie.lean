import Curl.Code.lib.«cookie.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/cookie.c`: bodies that call functions

`Curl_cookie_list`, `Curl_cookie_run`.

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

namespace Curl.Proof.Inferred2.LibCookie

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cookie_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_lock`, `cookie_list`, `Curl_share_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cookie_list_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_list.params.map (·.ty)
  retTy := Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_list.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_list.retTy rv⌝

theorem Curl_cookie_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cookie_list" ++ prog.globalEnv).lookup "Curl_share_lock" = none)
    (hce0 : enumConst? prog.tags "Curl_share_lock" = none)
    (hcp0 : prog.fnProtos "Curl_share_lock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_lock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "Curl_cookie_list" ++ prog.globalEnv).lookup "cookie_list" = none)
    (hce1 : enumConst? prog.tags "cookie_list" = none)
    (hcp1 : prog.fnProtos "cookie_list" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_easy")))] false (.ptr (.structTy "curl_slist")) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_easy")))] false (.ptr (.structTy "curl_slist")) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_easy")))] false (.ptr (.structTy "curl_slist")) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "cookie_list" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_easy")))] false (.ptr (.structTy "curl_slist")) P1))
    (hcl2 : (prog.fnStatics "Curl_cookie_list" ++ prog.globalEnv).lookup "Curl_share_unlock" = none)
    (hce2 : enumConst? prog.tags "Curl_share_unlock" = none)
    (hcp2 : prog.fnProtos "Curl_share_unlock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_unlock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P2))
    (hen0 : enumConst? prog.tags "CURL_LOCK_DATA_COOKIE" = some 2)
    (hgl0 : (prog.fnStatics "Curl_cookie_list" ++ prog.globalEnv).lookup "CURL_LOCK_DATA_COOKIE" = none)
    (hen1 : enumConst? prog.tags "CURL_LOCK_ACCESS_SINGLE" = some 2)
    (hgl1 : (prog.fnStatics "Curl_cookie_list" ++ prog.globalEnv).lookup "CURL_LOCK_ACCESS_SINGLE" = none) :
    PCMBodyValid prog cfg ext n "Curl_cookie_list" Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_list (Curl_cookie_list_inferred_spec prog.tags P0 P1 P2) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cookie_run`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_lock`, `Curl_share_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cookie_run_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_run.params.map (·.ty)
  retTy := Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_run.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1296 < ptrDiffLimit ∧ g.2.2.2.1 + 2032 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1296) g.2.2.2.2.1 (.ptr (.structTy "CookieInfo")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 2032) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_run.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1296) g.2.2.2.2.1 (.ptr (.structTy "CookieInfo")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 2032) (.int .u8)

theorem Curl_cookie_run_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cookie_run" ++ prog.globalEnv).lookup "Curl_share_lock" = none)
    (hce0 : enumConst? prog.tags "Curl_share_lock" = none)
    (hcp0 : prog.fnProtos "Curl_share_lock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_lock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "Curl_cookie_run" ++ prog.globalEnv).lookup "Curl_share_unlock" = none)
    (hce1 : enumConst? prog.tags "Curl_share_unlock" = none)
    (hcp1 : prog.fnProtos "Curl_share_unlock" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_unlock" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "cookies" = some (1296, (.ptr (.structTy "CookieInfo"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "CookieInfo") "running" = some (2032, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hen0 : enumConst? prog.tags "CURL_LOCK_DATA_COOKIE" = some 2)
    (hgl0 : (prog.fnStatics "Curl_cookie_run" ++ prog.globalEnv).lookup "CURL_LOCK_DATA_COOKIE" = none)
    (hen1 : enumConst? prog.tags "CURL_LOCK_ACCESS_SINGLE" = some 2)
    (hgl1 : (prog.fnStatics "Curl_cookie_run" ++ prog.globalEnv).lookup "CURL_LOCK_ACCESS_SINGLE" = none) :
    PCMBodyValid prog cfg ext n "Curl_cookie_run" Curl.Lib.Cookie.sourceTU_fn_Curl_cookie_run (Curl_cookie_run_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibCookie
