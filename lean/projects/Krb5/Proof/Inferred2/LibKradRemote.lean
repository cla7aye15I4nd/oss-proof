import Krb5.Code.src.lib.krad.«remote.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krad/remote.c`: bodies that call functions

`kr_remote_free`, `remote_disconnect`.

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

namespace Krb5.Proof.Inferred2.LibKradRemote

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kr_remote_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kr_remote_cancel_all`, `free`, `remote_disconnect`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kr_remote_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Remote.sourceTU_fn_kr_remote_free.params.map (·.ty)
  retTy := Krb5.LibKrad.Remote.sourceTU_fn_kr_remote_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G1 × G2 × G1 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "addrinfo")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.structTy "sockaddr")) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.null] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrad.Remote.sourceTU_fn_kr_remote_free.retTy rv⌝

theorem kr_remote_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kr_remote_free" ++ prog.globalEnv).lookup "kr_remote_cancel_all" = none)
    (hce0 : enumConst? prog.tags "kr_remote_cancel_all" = none)
    (hcp0 : prog.fnProtos "kr_remote_cancel_all" = some ((PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kr_remote_cancel_all" (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P0))
    (hcl1 : (prog.fnStatics "kr_remote_free" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "kr_remote_free" ++ prog.globalEnv).lookup "remote_disconnect" = none)
    (hce2 : enumConst? prog.tags "remote_disconnect" = none)
    (hcp2 : prog.fnProtos "remote_disconnect" = some ((PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "remote_disconnect" (PCMFnSpec.handed [(.ptr (.typedef "krad_remote" (.structTy "krad_remote_st")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "krad_remote_st") "secret" = some (32, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krad_remote_st") "info" = some (40, (.ptr (.structTy "addrinfo"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "addrinfo") "ai_addr" = some (24, (.ptr (.structTy "sockaddr")))) :
    PCMBodyValid prog cfg ext n "kr_remote_free" Krb5.LibKrad.Remote.sourceTU_fn_kr_remote_free (kr_remote_free_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, gc0, gc1, gc2, gc3, gc4, gc5, gc6⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `remote_disconnect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `close`, `verto_del`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def remote_disconnect_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Remote.sourceTU_fn_remote_disconnect.params.map (·.ty)
  retTy := Krb5.LibKrad.Remote.sourceTU_fn_remote_disconnect.retTy
  ghost := BlockId × Nat × BitVec 32 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.ptr (.typedef "verto_ev" (.structTy "verto_ev"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.int IntKind.i32 g.2.2.1] ∗
    P1 g.2.2.2.2.2 [g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrad.Remote.sourceTU_fn_remote_disconnect.retTy rv⌝

theorem remote_disconnect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "remote_disconnect" ++ prog.globalEnv).lookup "close" = none)
    (hce0 : enumConst? prog.tags "close" = none)
    (hcp0 : prog.fnProtos "close" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "close" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "remote_disconnect" ++ prog.globalEnv).lookup "verto_del" = none)
    (hce1 : enumConst? prog.tags "verto_del" = none)
    (hcp1 : prog.fnProtos "verto_del" = some ((PCMFnSpec.handed [(.ptr (.typedef "verto_ev" (.structTy "verto_ev")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "verto_ev" (.structTy "verto_ev")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "verto_ev" (.structTy "verto_ev")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "verto_del" (PCMFnSpec.handed [(.ptr (.typedef "verto_ev" (.structTy "verto_ev")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krad_remote_st") "fd" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "krad_remote_st") "io" = some (24, (.ptr (.typedef "verto_ev" (.structTy "verto_ev"))))) :
    PCMBodyValid prog cfg ext n "remote_disconnect" Krb5.LibKrad.Remote.sourceTU_fn_remote_disconnect (remote_disconnect_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKradRemote
