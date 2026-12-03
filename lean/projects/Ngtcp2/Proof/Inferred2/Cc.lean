import Ngtcp2.Code.lib.«ngtcp2_cc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_cc.c`: bodies that call functions

`ngtcp2_cc_reno_cc_on_persistent_congestion`, `reno_cc_reset`.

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

namespace Ngtcp2.Proof.Inferred2.Cc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_cc_reno_cc_on_persistent_congestion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `set_pacing_rate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_cc_reno_cc_on_persistent_congestion_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_reno_cc_on_persistent_congestion.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_reno_cc_on_persistent_congestion.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 128) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_reno_cc_on_persistent_congestion.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 112) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 128) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1)

theorem ngtcp2_cc_reno_cc_on_persistent_congestion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_cc_reno_cc_on_persistent_congestion" ++ prog.globalEnv).lookup "set_pacing_rate" = none)
    (hce0 : enumConst? prog.tags "set_pacing_rate" = none)
    (hcp0 : prog.fnProtos "set_pacing_rate" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "set_pacing_rate" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "cwnd" = some (112, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "max_tx_udp_payload_size" = some (144, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "congestion_recovery_start_ts" = some (128, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_cc_reno_cc_on_persistent_congestion" Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_reno_cc_on_persistent_congestion (ngtcp2_cc_reno_cc_on_persistent_congestion_inferred_spec prog.tags P0) := by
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
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `reno_cc_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_pacing_rate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def reno_cc_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_reno_cc_reset.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_reno_cc_reset.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_reno_cc_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem reno_cc_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "reno_cc_reset" ++ prog.globalEnv).lookup "init_pacing_rate" = none)
    (hce0 : enumConst? prog.tags "init_pacing_rate" = none)
    (hcp0 : prog.fnProtos "init_pacing_rate" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_pacing_rate" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_conn_stat" (.structTy "ngtcp2_conn_stat")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_reno") "pending_add" = some (88, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "reno_cc_reset" Ngtcp2.Cc.sourceTU_fn_reno_cc_reset (reno_cc_reset_inferred_spec prog.tags P0) := by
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

end Ngtcp2.Proof.Inferred2.Cc
