import Ngtcp2.Code.lib.«ngtcp2_rtb.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_rtb.c`: bodies proved under an inferred footprint

`ngtcp2_rtb_reset_cc_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Rtb

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_rtb_reset_cc_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_rtb_reset_cc_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_reset_cc_state.params.map (·.ty)
  retTy := Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_reset_cc_state.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 232 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_reset_cc_state.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ngtcp2_rtb_reset_cc_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rtb") "cc_pkt_num" = some (224, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rtb") "cc_bytes_in_flight" = some (232, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rtb_reset_cc_state" Ngtcp2.Rtb.sourceTU_fn_ngtcp2_rtb_reset_cc_state (ngtcp2_rtb_reset_cc_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred.Rtb
