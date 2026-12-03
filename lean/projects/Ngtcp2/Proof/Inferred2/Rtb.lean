import Ngtcp2.Code.lib.«ngtcp2_rtb.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_rtb.c`: bodies that call functions

`ngtcp2_rtb_empty`, `rtb_discard_loss`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Rtb

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_rtb_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ksl_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_rtb_empty_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_empty.params.map (·.ty)
  retTy := Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_empty.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_empty.retTy rv⌝

theorem ngtcp2_rtb_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_rtb_empty" ++ prog.globalEnv).lookup "ngtcp2_ksl_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ksl_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ksl_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ksl_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rtb") "ents" = some (16, (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rtb_empty" Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_empty (ngtcp2_rtb_empty_inferred_spec prog.tags P0) := by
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

/-- `rtb_discard_loss`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rtb_tracks_loss`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rtb_discard_loss_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rtb.sourceTU_fn_rtb_discard_loss.params.map (·.ty)
  retTy := Ngtcp2.Rtb.sourceTU_fn_rtb_discard_loss.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 152) (.int .i32) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rtb.sourceTU_fn_rtb_discard_loss.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 152) (.int .i32)

theorem rtb_discard_loss_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rtb_discard_loss" ++ prog.globalEnv).lookup "rtb_tracks_loss" = none)
    (hce0 : enumConst? prog.tags "rtb_tracks_loss" = none)
    (hcp0 : prog.fnProtos "rtb_tracks_loss" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_rtb" (.structTy "ngtcp2_rtb")))), (.ptr (.const_ (.typedef "ngtcp2_rtb_entry" (.structTy "ngtcp2_rtb_entry"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_rtb" (.structTy "ngtcp2_rtb")))), (.ptr (.const_ (.typedef "ngtcp2_rtb_entry" (.structTy "ngtcp2_rtb_entry"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_rtb" (.structTy "ngtcp2_rtb")))), (.ptr (.const_ (.typedef "ngtcp2_rtb_entry" (.structTy "ngtcp2_rtb_entry"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rtb_tracks_loss" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_rtb" (.structTy "ngtcp2_rtb")))), (.ptr (.const_ (.typedef "ngtcp2_rtb_entry" (.structTy "ngtcp2_rtb_entry"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rtb") "rst" = some (144, (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "loss_recovery_undo" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "rtb_discard_loss" Ngtcp2.Rtb.sourceTU_fn_rtb_discard_loss (rtb_discard_loss_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Rtb
