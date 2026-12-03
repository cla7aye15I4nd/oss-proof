import Ngtcp2.Code.lib.«ngtcp2_dcidtr.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_dcidtr.c`: bodies proved under an inferred footprint

`ngtcp2_dcidtr_tracked_active_cid_token_len`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Dcidtr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_dcidtr_tracked_active_cid_token_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_dcidtr_tracked_active_cid_token_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_tracked_active_cid_token_len.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_tracked_active_cid_token_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3704 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3704) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_tracked_active_cid_token_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3704) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ngtcp2_dcidtr_tracked_active_cid_token_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "active" = some (3192, (.anonStruct [("cid_tokens", (.array (.typedef "ngtcp2_cid_token3" (.structTy "ngtcp2_cid_token3")) (some 8))), ("len", (.typedef "size_t" (.int .u64)))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("cid_tokens", (.array (.typedef "ngtcp2_cid_token3" (.structTy "ngtcp2_cid_token3")) (some 8))), ("len", (.typedef "size_t" (.int .u64)))]) "len" = some (512, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_tracked_active_cid_token_len" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_tracked_active_cid_token_len (ngtcp2_dcidtr_tracked_active_cid_token_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred.Dcidtr
