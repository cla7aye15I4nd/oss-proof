import Curl.Code.lib.vtls.«vtls.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/vtls/vtls.c`: bodies that call functions

`Curl_alpn_copy`, `Curl_ssl_backend`.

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

namespace Curl.Proof.Inferred2.LibVtlsVtls

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_alpn_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_alpn_copy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.Vtls.sourceTU_fn_Curl_alpn_copy.params.map (·.ty)
  retTy := Curl.LibVtls.Vtls.sourceTU_fn_Curl_alpn_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "alpn_spec")))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Vtls.sourceTU_fn_Curl_alpn_copy.retTy rv⌝

theorem Curl_alpn_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_alpn_copy" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "Curl_alpn_copy" Curl.LibVtls.Vtls.sourceTU_fn_Curl_alpn_copy (Curl_alpn_copy_inferred_spec prog.tags P0) := by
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

/-- `Curl_ssl_backend`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `multissl_setup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_ssl_backend_inferred_spec (tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_backend.params.map (·.ty)
  retTy := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_backend.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b0 0 g.2.2.1 (.ptr (.const_ (.structTy "Curl_ssl"))) (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "curl_sslbackend" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_backend.retTy rv⌝ ∗
    PointsTo tags b0 0 g.2.2.1 (.ptr (.const_ (.structTy "Curl_ssl"))) (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "curl_sslbackend" (.int .u32)) (.int .u32 g.2.2.2.1)

theorem Curl_ssl_backend_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_ssl_backend" ++ prog.globalEnv).lookup "multissl_setup" = none)
    (hce0 : enumConst? prog.tags "multissl_setup" = none)
    (hcp0 : prog.fnProtos "multissl_setup" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_ssl")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_ssl")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_ssl")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "multissl_setup" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_ssl")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_ssl") "info" = some (0, (.typedef "curl_ssl_backend" (.structTy "curl_ssl_backend"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_ssl_backend") "id" = some (0, (.typedef "curl_sslbackend" (.int .u32))))
    (hgv0 : (prog.fnStatics "Curl_ssl_backend" ++ prog.globalEnv).lookup "Curl_ssl" = some (b0, (.ptr (.const_ (.structTy "Curl_ssl"))))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_backend" Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_backend (Curl_ssl_backend_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b1, o1, q, v1, gc0⟩
  have ⟨⟨_heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt _hlim0
  pcm_run

end

end Curl.Proof.Inferred2.LibVtlsVtls
