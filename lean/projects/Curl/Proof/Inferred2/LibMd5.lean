import Curl.Code.lib.«md5.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/md5.c`: bodies that call functions

`Curl_MD5_update`, `my_md5_final`, `my_md5_update`.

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

namespace Curl.Proof.Inferred2.LibMd5

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_MD5_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `my_md5_update`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_MD5_update_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Md5.sourceTU_fn_Curl_MD5_update.params.map (·.ty)
  retTy := Curl.Lib.Md5.sourceTU_fn_Curl_MD5_update.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Md5.sourceTU_fn_Curl_MD5_update.retTy rv⌝

theorem Curl_MD5_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_MD5_update" ++ prog.globalEnv).lookup "my_md5_update" = none)
    (hce0 : enumConst? prog.tags "my_md5_update" = none)
    (hcp0 : prog.fnProtos "my_md5_update" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "my_md5_update" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_MD5_update" Curl.Lib.Md5.sourceTU_fn_Curl_MD5_update (Curl_MD5_update_inferred_spec prog.tags P0) := by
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

/-- `my_md5_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `EVP_DigestFinal_ex`, `EVP_MD_CTX_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def my_md5_final_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Md5.sourceTU_fn_my_md5_final.params.map (·.ty)
  retTy := Curl.Lib.Md5.sourceTU_fn_my_md5_final.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null] ∗
    P1 g.2.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Md5.sourceTU_fn_my_md5_final.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))

theorem my_md5_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "my_md5_final" ++ prog.globalEnv).lookup "EVP_DigestFinal_ex" = none)
    (hce0 : enumConst? prog.tags "EVP_DigestFinal_ex" = none)
    (hcp0 : prog.fnProtos "EVP_DigestFinal_ex" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_DigestFinal_ex" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "my_md5_final" ++ prog.globalEnv).lookup "EVP_MD_CTX_free" = none)
    (hce1 : enumConst? prog.tags "EVP_MD_CTX_free" = none)
    (hcp1 : prog.fnProtos "EVP_MD_CTX_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "EVP_MD_CTX_free" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "my_md5_final" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl1 : (prog.fnStatics "my_md5_final" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "my_md5_final" Curl.Lib.Md5.sourceTU_fn_my_md5_final (my_md5_final_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0, gc1⟩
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

/-- `my_md5_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `EVP_DigestUpdate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def my_md5_update_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Md5.sourceTU_fn_my_md5_update.params.map (·.ty)
  retTy := Curl.Lib.Md5.sourceTU_fn_my_md5_update.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Md5.sourceTU_fn_my_md5_update.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2.2.2.2.1

theorem my_md5_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "my_md5_update" ++ prog.globalEnv).lookup "EVP_DigestUpdate" = none)
    (hce0 : enumConst? prog.tags "EVP_DigestUpdate" = none)
    (hcp0 : prog.fnProtos "EVP_DigestUpdate" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_DigestUpdate" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "my_md5_update" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl1 : (prog.fnStatics "my_md5_update" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "my_md5_update" Curl.Lib.Md5.sourceTU_fn_my_md5_update (my_md5_update_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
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

end Curl.Proof.Inferred2.LibMd5
