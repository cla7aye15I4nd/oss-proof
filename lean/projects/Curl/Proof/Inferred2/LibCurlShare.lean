import Curl.Code.lib.«curl_share.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curl_share.c`: bodies that call functions

`Curl_share_lock`, `Curl_share_unlock`.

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

namespace Curl.Proof.Inferred2.LibCurlShare

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_share_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_lock_share`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_share_lock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlShare.sourceTU_fn_Curl_share_lock.params.map (·.ty)
  retTy := Curl.Lib.CurlShare.sourceTU_fn_Curl_share_lock.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_share")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CurlShare.sourceTU_fn_Curl_share_lock.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "Curl_share")) g.2.2.2.2.2.1

theorem Curl_share_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_share_lock" ++ prog.globalEnv).lookup "Curl_share_lock_share" = none)
    (hce0 : enumConst? prog.tags "Curl_share_lock_share" = none)
    (hcp0 : prog.fnProtos "Curl_share_lock_share" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_lock_share" (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32)), (.typedef "curl_lock_access" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "share" = some (40, (.ptr (.structTy "Curl_share")))) :
    PCMBodyValid prog cfg ext n "Curl_share_lock" Curl.Lib.CurlShare.sourceTU_fn_Curl_share_lock (Curl_share_lock_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_share_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_share_unlock_share`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_share_unlock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlShare.sourceTU_fn_Curl_share_unlock.params.map (·.ty)
  retTy := Curl.Lib.CurlShare.sourceTU_fn_Curl_share_unlock.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.1 (.ptr (.structTy "Curl_share")) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CurlShare.sourceTU_fn_Curl_share_unlock.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.1 (.ptr (.structTy "Curl_share")) g.2.2.2.2.1

theorem Curl_share_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_share_unlock" ++ prog.globalEnv).lookup "Curl_share_unlock_share" = none)
    (hce0 : enumConst? prog.tags "Curl_share_unlock_share" = none)
    (hcp0 : prog.fnProtos "Curl_share_unlock_share" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_share_unlock_share" (PCMFnSpec.handed [(.ptr (.structTy "Curl_share")), (.ptr (.structTy "Curl_easy")), (.typedef "curl_lock_data" (.int .u32))] false (.typedef "CURLSHcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "share" = some (40, (.ptr (.structTy "Curl_share")))) :
    PCMBodyValid prog cfg ext n "Curl_share_unlock" Curl.Lib.CurlShare.sourceTU_fn_Curl_share_unlock (Curl_share_unlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlShare
