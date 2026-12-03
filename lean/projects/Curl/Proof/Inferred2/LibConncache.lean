import Curl.Code.lib.«conncache.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/conncache.c`: bodies that call functions

`cpool_evict_conn`, `sigpipe_apply`, `sigpipe_init`, `sigpipe_restore`.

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

namespace Curl.Proof.Inferred2.LibConncache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cpool_evict_conn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cpool_conn_close`, `cpool_remove_conn`, `Curl_cshutdn_terminate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cpool_evict_conn_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Conncache.sourceTU_fn_cpool_evict_conn.params.map (·.ty)
  retTy := Curl.Lib.Conncache.sourceTU_fn_cpool_evict_conn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_share")) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Conncache.sourceTU_fn_cpool_evict_conn.retTy rv⌝

theorem cpool_evict_conn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cpool_evict_conn" ++ prog.globalEnv).lookup "cpool_conn_close" = none)
    (hce0 : enumConst? prog.tags "cpool_conn_close" = none)
    (hcp0 : prog.fnProtos "cpool_conn_close" = some ((PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cpool_conn_close" (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0))
    (hcl1 : (prog.fnStatics "cpool_evict_conn" ++ prog.globalEnv).lookup "cpool_remove_conn" = none)
    (hce1 : enumConst? prog.tags "cpool_remove_conn" = none)
    (hcp1 : prog.fnProtos "cpool_remove_conn" = some ((PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "connectdata"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "connectdata"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "connectdata"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "cpool_remove_conn" (PCMFnSpec.handed [(.ptr (.structTy "cpool")), (.ptr (.structTy "connectdata"))] false .void P1))
    (hcl2 : (prog.fnStatics "cpool_evict_conn" ++ prog.globalEnv).lookup "Curl_cshutdn_terminate" = none)
    (hce2 : enumConst? prog.tags "Curl_cshutdn_terminate" = none)
    (hcp2 : prog.fnProtos "Curl_cshutdn_terminate" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_cshutdn_terminate" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "cpool") "share" = some (112, (.ptr (.structTy "Curl_share")))) :
    PCMBodyValid prog cfg ext n "cpool_evict_conn" Curl.Lib.Conncache.sourceTU_fn_cpool_evict_conn (cpool_evict_conn_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sigpipe_apply`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `sigpipe_restore`, `sigpipe_ignore`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sigpipe_apply_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Conncache.sourceTU_fn_sigpipe_apply.params.map (·.ty)
  retTy := Curl.Lib.Conncache.sourceTU_fn_sigpipe_apply.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 1292 < ptrDiffLimit ∧ g.2.2.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1292) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Conncache.sourceTU_fn_sigpipe_apply.retTy rv⌝

theorem sigpipe_apply_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sigpipe_apply" ++ prog.globalEnv).lookup "sigpipe_restore" = none)
    (hce0 : enumConst? prog.tags "sigpipe_restore" = none)
    (hcp0 : prog.fnProtos "sigpipe_restore" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "sigpipe_restore" (PCMFnSpec.handed [(.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0))
    (hcl1 : (prog.fnStatics "sigpipe_apply" ++ prog.globalEnv).lookup "sigpipe_ignore" = none)
    (hce1 : enumConst? prog.tags "sigpipe_ignore" = none)
    (hcp1 : prog.fnProtos "sigpipe_ignore" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "sigpipe_ignore" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UserDefined") "no_signal" = some (924, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_sigpipe_ctx") "no_signal" = some (152, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "sigpipe_apply" Curl.Lib.Conncache.sourceTU_fn_sigpipe_apply (sigpipe_apply_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1⟩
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

/-- `sigpipe_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sigpipe_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Conncache.sourceTU_fn_sigpipe_init.params.map (·.ty)
  retTy := Curl.Lib.Conncache.sourceTU_fn_sigpipe_init.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.int .u8) (.int .u8 g.2.2.1) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "Curl_sigpipe_ctx")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Conncache.sourceTU_fn_sigpipe_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.int .u8)

theorem sigpipe_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sigpipe_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_sigpipe_ctx") "no_signal" = some (152, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "sigpipe_init" Curl.Lib.Conncache.sourceTU_fn_sigpipe_init (sigpipe_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sigpipe_restore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `sigaction`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sigpipe_restore_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Conncache.sourceTU_fn_sigpipe_restore.params.map (·.ty)
  retTy := Curl.Lib.Conncache.sourceTU_fn_sigpipe_restore.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 13), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Conncache.sourceTU_fn_sigpipe_restore.retTy rv⌝

theorem sigpipe_restore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sigpipe_restore" ++ prog.globalEnv).lookup "sigaction" = none)
    (hce0 : enumConst? prog.tags "sigaction" = none)
    (hcp0 : prog.fnProtos "sigaction" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.structTy "sigaction"))), (.ptr (.structTy "sigaction"))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.structTy "sigaction"))), (.ptr (.structTy "sigaction"))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.structTy "sigaction"))), (.ptr (.structTy "sigaction"))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "sigaction" (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.structTy "sigaction"))), (.ptr (.structTy "sigaction"))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_sigpipe_ctx") "no_signal" = some (152, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_sigpipe_ctx") "old_pipe_act" = some (0, (.structTy "sigaction"))) :
    PCMBodyValid prog cfg ext n "sigpipe_restore" Curl.Lib.Conncache.sourceTU_fn_sigpipe_restore (sigpipe_restore_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibConncache
