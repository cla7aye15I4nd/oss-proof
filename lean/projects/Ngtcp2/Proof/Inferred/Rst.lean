import Ngtcp2.Code.lib.«ngtcp2_rst.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_rst.c`: bodies proved under an inferred footprint

`ngtcp2_rst_reset_rate_sample`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Rst

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_rst_reset_rate_sample`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_rst_reset_rate_sample_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset_rate_sample.params.map (·.ty)
  retTy := Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset_rate_sample.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2 + 152 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 152) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset_rate_sample.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 152) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ngtcp2_rst_reset_rate_sample_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "rs" = some (0, (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "interval" = some (0, (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "prior_ts" = some (24, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "tx_in_flight" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "lost" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "delivery_rate_sec" = some (152, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rst_reset_rate_sample" Ngtcp2.Rst.sourceTU_fn_ngtcp2_rst_reset_rate_sample (ngtcp2_rst_reset_rate_sample_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Ngtcp2.Proof.Inferred.Rst
