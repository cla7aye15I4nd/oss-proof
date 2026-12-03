import Krb5.Code.src.lib.krb5.krb.«kerrs.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/kerrs.c`: bodies that call functions

`k5_restore_ctx_error`, `krb5_clear_error_message`, `krb5_free_error_message`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbKerrs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_restore_ctx_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_clear_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_restore_ctx_error_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_restore_ctx_error.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_restore_ctx_error.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.int .i64) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.ptr (.int .i8)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i64) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 152) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_restore_ctx_error.retTy rv⌝

theorem k5_restore_ctx_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_restore_ctx_error" ++ prog.globalEnv).lookup "k5_clear_error" = none)
    (hce0 : enumConst? prog.tags "k5_clear_error" = none)
    (hcp0 : prog.fnProtos "k5_clear_error" = some ((PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_clear_error" (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "errinfo") "code" = some (0, (.int .i64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_context") "err" = some (152, (.structTy "errinfo")))
    (hfl2 : fieldLayout? prog.tags (.structTy "errinfo") "msg" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "k5_restore_ctx_error" Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_restore_ctx_error (k5_restore_ctx_error_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, gc0⟩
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

/-- `krb5_clear_error_message`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_clear_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_clear_error_message_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_clear_error_message.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_clear_error_message.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 152) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_clear_error_message.retTy rv⌝

theorem krb5_clear_error_message_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_clear_error_message" ++ prog.globalEnv).lookup "k5_clear_error" = none)
    (hce0 : enumConst? prog.tags "k5_clear_error" = none)
    (hcp0 : prog.fnProtos "k5_clear_error" = some ((PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_clear_error" (PCMFnSpec.handed [(.ptr (.structTy "errinfo"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "err" = some (152, (.structTy "errinfo"))) :
    PCMBodyValid prog cfg ext n "krb5_clear_error_message" Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_clear_error_message (krb5_clear_error_message_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_error_message`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_free_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_error_message_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_free_error_message.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_free_error_message.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 152) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_free_error_message.retTy rv⌝

theorem krb5_free_error_message_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_error_message" ++ prog.globalEnv).lookup "k5_free_error" = none)
    (hce0 : enumConst? prog.tags "k5_free_error" = none)
    (hcp0 : prog.fnProtos "k5_free_error" = some ((PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_free_error" (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "err" = some (152, (.structTy "errinfo"))) :
    PCMBodyValid prog cfg ext n "krb5_free_error_message" Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_krb5_free_error_message (krb5_free_error_message_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibKrb5KrbKerrs
