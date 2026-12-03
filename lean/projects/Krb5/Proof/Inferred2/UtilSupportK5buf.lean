import Krb5.Code.src.util.support.«k5buf.c»
import Krb5.Proof.Inferred.UtilSupportK5buf
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/support/k5buf.c`: bodies that call functions

`k5_buf_init_dynamic`, `k5_buf_init_dynamic_zap`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.UtilSupportK5buf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_buf_init_dynamic`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `set_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_buf_init_dynamic_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic.params.map (·.ty)
  retTy := Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "k5buftype" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2 [Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int)))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "k5buftype" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64))

theorem k5_buf_init_dynamic_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_buf_init_dynamic" ++ prog.globalEnv).lookup "malloc" = none)
    (hce0 : enumConst? prog.tags "malloc" = none)
    (hcp0 : prog.fnProtos "malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "k5_buf_init_dynamic" ++ prog.globalEnv).lookup "set_error" = none)
    (hce1 : enumConst? prog.tags "set_error" = none)
    (hcp1 : prog.fnProtos "set_error" = some ((Krb5.Proof.Inferred.UtilSupportK5buf.set_error_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilSupportK5buf.set_error_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilSupportK5buf.set_error_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "set_error" (Krb5.Proof.Inferred.UtilSupportK5buf.set_error_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "k5buf") "buftype" = some (0, (.enumTy "k5buftype" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "k5buf") "space" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "k5buf") "data" = some (8, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "k5buf") "len" = some (24, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "K5BUF_DYNAMIC" = some 2)
    (hgl0 : (prog.fnStatics "k5_buf_init_dynamic" ++ prog.globalEnv).lookup "K5BUF_DYNAMIC" = none) :
    PCMBodyValid prog cfg ext n "k5_buf_init_dynamic" Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic (k5_buf_init_dynamic_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

/-- `k5_buf_init_dynamic_zap`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_buf_init_dynamic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_buf_init_dynamic_zap_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic_zap.params.map (·.ty)
  retTy := Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic_zap.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.enumTy "k5buftype" true) (.int .u32 g.2.2.1) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic_zap.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "k5buftype" true)

theorem k5_buf_init_dynamic_zap_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_buf_init_dynamic_zap" ++ prog.globalEnv).lookup "k5_buf_init_dynamic" = none)
    (hce0 : enumConst? prog.tags "k5_buf_init_dynamic" = none)
    (hcp0 : prog.fnProtos "k5_buf_init_dynamic" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_init_dynamic" (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "k5buf") "buftype" = some (0, (.enumTy "k5buftype" true)))
    (hen0 : enumConst? prog.tags "K5BUF_DYNAMIC" = some 2)
    (hgl0 : (prog.fnStatics "k5_buf_init_dynamic_zap" ++ prog.globalEnv).lookup "K5BUF_DYNAMIC" = none)
    (hen1 : enumConst? prog.tags "K5BUF_DYNAMIC_ZAP" = some 3)
    (hgl1 : (prog.fnStatics "k5_buf_init_dynamic_zap" ++ prog.globalEnv).lookup "K5BUF_DYNAMIC_ZAP" = none) :
    PCMBodyValid prog cfg ext n "k5_buf_init_dynamic_zap" Krb5.UtilSupport.K5buf.sourceTU_fn_k5_buf_init_dynamic_zap (k5_buf_init_dynamic_zap_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.UtilSupportK5buf
