import Curl.Code.lib.«easy.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/easy.c`: bodies that call functions

`Curl_meta_reset`, `curl_global_init`, `curl_global_sslset`, `curl_global_trace`, `dup_frzn_strs`.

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

namespace Curl.Proof.Inferred2.LibEasy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_meta_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_hash_clean`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_meta_reset_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easy.sourceTU_fn_Curl_meta_reset.params.map (·.ty)
  retTy := Curl.Lib.Easy.sourceTU_fn_Curl_meta_reset.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 96) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easy.sourceTU_fn_Curl_meta_reset.retTy rv⌝

theorem Curl_meta_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_meta_reset" ++ prog.globalEnv).lookup "Curl_hash_clean" = none)
    (hce0 : enumConst? prog.tags "Curl_hash_clean" = none)
    (hcp0 : prog.fnProtos "Curl_hash_clean" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_hash_clean" (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "meta_hash" = some (96, (.structTy "Curl_hash"))) :
    PCMBodyValid prog cfg ext n "Curl_meta_reset" Curl.Lib.Easy.sourceTU_fn_Curl_meta_reset (Curl_meta_reset_inferred_spec prog.tags P0) := by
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

/-- `curl_global_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curl_simple_lock_lock`, `global_init`, `curl_simple_lock_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_global_init_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easy.sourceTU_fn_curl_global_init.params.map (·.ty)
  retTy := Curl.Lib.Easy.sourceTU_fn_curl_global_init.retTy
  ghost := BitVec 64 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.int .i64 g.1]⌝ ∗
    P0 g.2.1 [Val.ptr b1 0] ∗
    P1 g.2.2.1 [Val.int IntKind.i64 g.1, Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1)] ∗
    P2 g.2.2.2 [Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easy.sourceTU_fn_curl_global_init.retTy rv⌝

theorem curl_global_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_global_init" ++ prog.globalEnv).lookup "curl_simple_lock_lock" = none)
    (hce0 : enumConst? prog.tags "curl_simple_lock_lock" = none)
    (hcp0 : prog.fnProtos "curl_simple_lock_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_lock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0))
    (hcl1 : (prog.fnStatics "curl_global_init" ++ prog.globalEnv).lookup "global_init" = none)
    (hce1 : enumConst? prog.tags "global_init" = none)
    (hcp1 : prog.fnProtos "global_init" = some ((PCMFnSpec.handed [(.int .i64), .bool] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.int .i64), .bool] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.int .i64), .bool] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "global_init" (PCMFnSpec.handed [(.int .i64), .bool] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "curl_global_init" ++ prog.globalEnv).lookup "curl_simple_lock_unlock" = none)
    (hce2 : enumConst? prog.tags "curl_simple_lock_unlock" = none)
    (hcp2 : prog.fnProtos "curl_simple_lock_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_unlock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2))
    (hgv1 : (prog.fnStatics "curl_global_init" ++ prog.globalEnv).lookup "s_lock" = some (b1, (.typedef "atomic_int" (.atomic (.int .i32))))) :
    PCMBodyValid prog cfg ext n "curl_global_init" Curl.Lib.Easy.sourceTU_fn_curl_global_init (curl_global_init_inferred_spec prog.tags b1 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨_x0, gc0, gc1, gc2⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_global_sslset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curl_simple_lock_lock`, `Curl_init_sslset_nolock`, `curl_simple_lock_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_global_sslset_inferred_spec (_tags : TypeEnv) (b3 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easy.sourceTU_fn_curl_global_sslset.params.map (·.ty)
  retTy := Curl.Lib.Easy.sourceTU_fn_curl_global_sslset.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr b3 0] ∗
    P1 g.2.2.2.2.2.2.1 [Val.int IntKind.u32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [Val.ptr b3 0]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easy.sourceTU_fn_curl_global_sslset.retTy rv⌝

theorem curl_global_sslset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_global_sslset" ++ prog.globalEnv).lookup "curl_simple_lock_lock" = none)
    (hce0 : enumConst? prog.tags "curl_simple_lock_lock" = none)
    (hcp0 : prog.fnProtos "curl_simple_lock_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_lock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0))
    (hcl1 : (prog.fnStatics "curl_global_sslset" ++ prog.globalEnv).lookup "Curl_init_sslset_nolock" = none)
    (hce1 : enumConst? prog.tags "Curl_init_sslset_nolock" = none)
    (hcp1 : prog.fnProtos "Curl_init_sslset_nolock" = some ((PCMFnSpec.handed [(.typedef "curl_sslbackend" (.int .u32)), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.ptr (.const_ (.typedef "curl_ssl_backend" (.structTy "curl_ssl_backend"))))))] false (.typedef "CURLsslset" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.typedef "curl_sslbackend" (.int .u32)), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.ptr (.const_ (.typedef "curl_ssl_backend" (.structTy "curl_ssl_backend"))))))] false (.typedef "CURLsslset" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.typedef "curl_sslbackend" (.int .u32)), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.ptr (.const_ (.typedef "curl_ssl_backend" (.structTy "curl_ssl_backend"))))))] false (.typedef "CURLsslset" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_init_sslset_nolock" (PCMFnSpec.handed [(.typedef "curl_sslbackend" (.int .u32)), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.ptr (.const_ (.typedef "curl_ssl_backend" (.structTy "curl_ssl_backend"))))))] false (.typedef "CURLsslset" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "curl_global_sslset" ++ prog.globalEnv).lookup "curl_simple_lock_unlock" = none)
    (hce2 : enumConst? prog.tags "curl_simple_lock_unlock" = none)
    (hcp2 : prog.fnProtos "curl_simple_lock_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_unlock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2))
    (hgv3 : (prog.fnStatics "curl_global_sslset" ++ prog.globalEnv).lookup "s_lock" = some (b3, (.typedef "atomic_int" (.atomic (.int .i32))))) :
    PCMBodyValid prog cfg ext n "curl_global_sslset" Curl.Lib.Easy.sourceTU_fn_curl_global_sslset (curl_global_sslset_inferred_spec prog.tags b3 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  subst _ha2
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_global_trace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curl_simple_lock_lock`, `Curl_trc_opt`, `curl_simple_lock_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_global_trace_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easy.sourceTU_fn_curl_global_trace.params.map (·.ty)
  retTy := Curl.Lib.Easy.sourceTU_fn_curl_global_trace.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr b1 0] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easy.sourceTU_fn_curl_global_trace.retTy rv⌝

theorem curl_global_trace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_global_trace" ++ prog.globalEnv).lookup "curl_simple_lock_lock" = none)
    (hce0 : enumConst? prog.tags "curl_simple_lock_lock" = none)
    (hcp0 : prog.fnProtos "curl_simple_lock_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_lock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P0))
    (hcl1 : (prog.fnStatics "curl_global_trace" ++ prog.globalEnv).lookup "Curl_trc_opt" = none)
    (hce1 : enumConst? prog.tags "Curl_trc_opt" = none)
    (hcp1 : prog.fnProtos "Curl_trc_opt" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_trc_opt" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "curl_global_trace" ++ prog.globalEnv).lookup "curl_simple_lock_unlock" = none)
    (hce2 : enumConst? prog.tags "curl_simple_lock_unlock" = none)
    (hcp2 : prog.fnProtos "curl_simple_lock_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "curl_simple_lock_unlock" (PCMFnSpec.handed [(.ptr (.typedef "atomic_int" (.atomic (.int .i32))))] false .void P2))
    (hgv1 : (prog.fnStatics "curl_global_trace" ++ prog.globalEnv).lookup "s_lock" = some (b1, (.typedef "atomic_int" (.atomic (.int .i32))))) :
    PCMBodyValid prog cfg ext n "curl_global_trace" Curl.Lib.Easy.sourceTU_fn_curl_global_trace (curl_global_trace_inferred_spec prog.tags b1 P0 P1 P2) := by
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

/-- `dup_frzn_strs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_frzn_strs_dup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dup_frzn_strs_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easy.sourceTU_fn_dup_frzn_strs.params.map (·.ty)
  retTy := Curl.Lib.Easy.sourceTU_fn_dup_frzn_strs.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_frzn_strs")) ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Easy.sourceTU_fn_dup_frzn_strs.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_frzn_strs"))

theorem dup_frzn_strs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "dup_frzn_strs" ++ prog.globalEnv).lookup "Curl_frzn_strs_dup" = none)
    (hce0 : enumConst? prog.tags "Curl_frzn_strs_dup" = none)
    (hcp0 : prog.fnProtos "Curl_frzn_strs_dup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_frzn_strs"))] false (.ptr (.structTy "Curl_frzn_strs")) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_frzn_strs"))] false (.ptr (.structTy "Curl_frzn_strs")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_frzn_strs"))] false (.ptr (.structTy "Curl_frzn_strs")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_frzn_strs_dup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_frzn_strs"))] false (.ptr (.structTy "Curl_frzn_strs")) P0))
    (hen0 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl0 : (prog.fnStatics "dup_frzn_strs" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "dup_frzn_strs" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "dup_frzn_strs" Curl.Lib.Easy.sourceTU_fn_dup_frzn_strs (dup_frzn_strs_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibEasy
