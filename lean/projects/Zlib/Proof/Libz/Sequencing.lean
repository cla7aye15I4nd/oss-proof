import Zlib.Proof.Compress.Bound
import Zlib.Proof.Zutil.Basic

namespace Zlib.Proof

open C99 Machine C99.Sem Zlib.Spec

/-- Upgrade an ordinary contract to the checked public statement. Callers
supply the same precondition, invariant, alias guards and callback guarantees. -/
theorem checkOperandContract {prog gEnv m0 os0 ext Inv write c cb}
    (hlib : InitLibzProps prog gEnv m0 os0)
    (core : ContractSafeCb cb prog gEnv ext Inv write c) :
    ContractSafeCb cb prog gEnv ext Inv write c (checkedOperandAPIs.contains c.fnName) := by
  intro v owned m os args s hinv hcb hpre hty hd hg hcall
  obtain ⟨hsafe, rest⟩ := core v owned m os args s hinv hcb hpre hty hd hg hcall
  refine ⟨?_, rest⟩
  split
  · rename_i covered
    refine ⟨hsafe, BinarySequencing.safe_of_noConflict hsafe ?_⟩
    simp [checkedOperandAPIs] at covered
    rcases covered with hv | hc | hw | hf
    · rw [hv] at hcall
      exact BinarySequencing.noConflict_stringGetter (prog_fns_zlibVersion hlib) (prog_fnProtos_zlibVersion hlib) hcall
    · rw [hc] at hcall
      exact compressBound_z_noConflict hlib hcall
    · rw [hw] at hcall
      exact compressBound_noConflict hlib hcall
    · rw [hf] at hcall
      exact zlibCompileFlags_noConflict hlib hcall
  · exact hsafe

end Zlib.Proof
