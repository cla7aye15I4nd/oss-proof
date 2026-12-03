import Libssh2.Code.src.«agent.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/agent.c`: bodies proved under an inferred footprint

`agent_publickey_to_external`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Agent

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `agent_publickey_to_external`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def agent_publickey_to_external_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Agent.sourceTU_fn_agent_publickey_to_external.params.map (·.ty)
  retTy := Libssh2.Agent.sourceTU_fn_agent_publickey_to_external.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 24) (.int .u32) ∗
    PointsToAny tags g.1 (g.2 + 32) (.ptr .void)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Agent.sourceTU_fn_agent_publickey_to_external.retTy rv⌝

theorem agent_publickey_to_external_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "agent_publickey") "external" = some (24, (.structTy "libssh2_agent_publickey")))
    (hfl1 : fieldLayout? prog.tags (.structTy "libssh2_agent_publickey") "magic" = some (0, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "libssh2_agent_publickey") "node" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "agent_publickey_to_external" Libssh2.Agent.sourceTU_fn_agent_publickey_to_external (agent_publickey_to_external_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred.Agent
