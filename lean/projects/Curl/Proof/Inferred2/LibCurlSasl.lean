import Curl.Code.lib.«curl_sasl.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curl_sasl.c`: bodies that call functions

`sasl_choose_oauth2`, `sasl_choose_plain`.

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

namespace Curl.Proof.Inferred2.LibCurlSasl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sasl_choose_oauth2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_auth_create_xoauth_bearer_message`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sasl_choose_oauth2_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_oauth2.params.map (·.ty)
  retTy := Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_oauth2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 16 × BitVec 8 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 1292 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 + 30 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1292) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "SASL")) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.typedef "saslstate" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 64) (.typedef "CURLcode" (.int .u32)) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_creds")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 28) (.int .u16) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 30) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 40) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_oauth2.retTy rv⌝

theorem sasl_choose_oauth2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sasl_choose_oauth2" ++ prog.globalEnv).lookup "Curl_auth_create_xoauth_bearer_message" = none)
    (hce0 : enumConst? prog.tags "Curl_auth_create_xoauth_bearer_message" = none)
    (hcp0 : prog.fnProtos "Curl_auth_create_xoauth_bearer_message" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_auth_create_xoauth_bearer_message" (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "sasl_ctx") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "creds" = some (48, (.ptr (.structTy "Curl_creds"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_creds") "oauth_bearer" = some (16, (.ptr (.const_ (.int .i8)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "sasl_ctx") "enabledmechs" = some (16, (.int .u16)))
    (hfl4 : fieldLayout? prog.tags (.structTy "sasl_ctx") "mech" = some (24, (.ptr (.const_ (.int .i8)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "sasl_ctx") "state1" = some (32, (.typedef "saslstate" (.int .u32))))
    (hfl6 : fieldLayout? prog.tags (.structTy "sasl_ctx") "sasl" = some (0, (.ptr (.structTy "SASL"))))
    (hfl7 : fieldLayout? prog.tags (.structTy "SASL") "authused" = some (28, (.int .u16)))
    (hfl8 : fieldLayout? prog.tags (.structTy "SASL") "force_ir" = some (30, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl9 : fieldLayout? prog.tags (.structTy "sasl_ctx") "result" = some (64, (.typedef "CURLcode" (.int .u32))))
    (hfl10 : fieldLayout? prog.tags (.structTy "sasl_ctx") "resp" = some (40, (.structTy "bufref")))
    (hfl11 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl12 : fieldLayout? prog.tags (.structTy "UserDefined") "sasl_ir" = some (924, (.bitField (.typedef "curl_bit" (.int .u32)) 1 7)))
    (hen0 : enumConst? prog.tags "SASL_OAUTH2" = some 11)
    (hgl0 : (prog.fnStatics "sasl_choose_oauth2" ++ prog.globalEnv).lookup "SASL_OAUTH2" = none) :
    PCMBodyValid prog cfg ext n "sasl_choose_oauth2" Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_oauth2 (sasl_choose_oauth2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, q, v11, v4, v3, v9, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sasl_choose_plain`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_auth_create_plain_message`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sasl_choose_plain_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_plain.params.map (·.ty)
  retTy := Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_plain.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 16 × BitVec 8 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 1292 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 30 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1292) g.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "SASL")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.typedef "saslstate" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 64) (.typedef "CURLcode" (.int .u32)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 28) (.int .u16) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 30) g.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_creds")) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 40) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_plain.retTy rv⌝

theorem sasl_choose_plain_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sasl_choose_plain" ++ prog.globalEnv).lookup "Curl_auth_create_plain_message" = none)
    (hce0 : enumConst? prog.tags "Curl_auth_create_plain_message" = none)
    (hcp0 : prog.fnProtos "Curl_auth_create_plain_message" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_auth_create_plain_message" (PCMFnSpec.handed [(.ptr (.structTy "Curl_creds")), (.ptr (.structTy "bufref"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "sasl_ctx") "enabledmechs" = some (16, (.int .u16)))
    (hfl1 : fieldLayout? prog.tags (.structTy "sasl_ctx") "mech" = some (24, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "sasl_ctx") "state1" = some (32, (.typedef "saslstate" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "sasl_ctx") "sasl" = some (0, (.ptr (.structTy "SASL"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "SASL") "authused" = some (28, (.int .u16)))
    (hfl5 : fieldLayout? prog.tags (.structTy "SASL") "force_ir" = some (30, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl6 : fieldLayout? prog.tags (.structTy "sasl_ctx") "result" = some (64, (.typedef "CURLcode" (.int .u32))))
    (hfl7 : fieldLayout? prog.tags (.structTy "sasl_ctx") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl8 : fieldLayout? prog.tags (.structTy "connectdata") "creds" = some (48, (.ptr (.structTy "Curl_creds"))))
    (hfl9 : fieldLayout? prog.tags (.structTy "sasl_ctx") "resp" = some (40, (.structTy "bufref")))
    (hfl10 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl11 : fieldLayout? prog.tags (.structTy "UserDefined") "sasl_ir" = some (924, (.bitField (.typedef "curl_bit" (.int .u32)) 1 7)))
    (hen0 : enumConst? prog.tags "SASL_PLAIN" = some 1)
    (hgl0 : (prog.fnStatics "sasl_choose_plain" ++ prog.globalEnv).lookup "SASL_PLAIN" = none) :
    PCMBodyValid prog cfg ext n "sasl_choose_plain" Curl.Lib.CurlSasl.sourceTU_fn_sasl_choose_plain (sasl_choose_plain_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v9, v0, v5, v7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlSasl
