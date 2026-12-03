import Ngtcp2.Code.lib.«ngtcp2_rst.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_rst.c`: bodies that call functions

`ngtcp2_rst_init`, `ngtcp2_rst_reset`.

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

namespace Ngtcp2.Proof.Inferred2.Rst

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_rst_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_rst_reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_rst_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_init.params.map (·.ty)
  retTy := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ngtcp2_rst_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_rst_init" ++ prog.globalEnv).lookup "ngtcp2_rst_reset" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_rst_reset" = none)
    (hcp0 : prog.fnProtos "ngtcp2_rst_reset" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_rst_reset" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "pkt_id" = some (128, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "loss_recovery_id" = some (136, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rst_init" Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_init (ngtcp2_rst_init_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_rst_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_rs_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_rst_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset.params.map (·.ty)
  retTy := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 156) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.int .i32) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 156) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.int .i32)

theorem ngtcp2_rst_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_rst_reset" ++ prog.globalEnv).lookup "ngtcp2_rs_init" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_rs_init" = none)
    (hcp0 : prog.fnProtos "ngtcp2_rs_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_rs_init" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "rs" = some (0, (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "delivered" = some (88, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "delivered_ts" = some (96, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "first_sent_ts" = some (104, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "app_limited" = some (112, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "is_cwnd_limited" = some (156, (.int .i32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "lost" = some (120, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "loss_recovery_pending" = some (144, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "loss_recovery_undo" = some (152, (.int .i32)))
    (hfl9 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "reset_ts_next_on_pkt_sent" = some (160, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rst_reset" Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset (ngtcp2_rst_reset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Rst
