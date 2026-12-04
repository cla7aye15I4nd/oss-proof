import C99.Proof.SequencingQuery
import Zlib.Proof.Core.ProgLookupAll
import Zlib.Proof.Compress.Bound
import Zlib.Proof.Zutil.Basic

namespace Zlib.Proof

open C99 Machine C99.Sem Zlib.Spec

/-- Each checked name denotes an actual public contract and is counted once. -/
theorem checkedOperandAPIs_public : checkedOperandAPIs.Nodup ∧
    checkedOperandAPIs.all (fun sym => (Zlib.allContracts.map (·.fnName)).contains sym) = true := by
  decide

/-- Every public function whose translated body passes the query checker is
included in the checked safety statement. -/
theorem checkedOperandAPIs_coverQueries :
    Zlib.allFiles.all (fun tu => tu.items.all (fun item => match item with
      | .fnDef f => match f.body with
        | .block ss => !((Zlib.allContracts.map (·.fnName)).contains f.name &&
            BinarySequencing.queryResult f.retTy && ss.all BinarySequencing.queryStmt) ||
            checkedOperandAPIs.contains f.name
        | _ => true
      | _ => true)) = true := by
  decide

/-- Upgrade an ordinary contract to the checked public statement. Callers
supply the same precondition, invariant, alias guards and callback guarantees. -/
theorem checkOperandContract {prog gEnv m0 os0 ext Inv write c cb}
    (hlib : InitLibzAllProps prog gEnv m0 os0)
    (core : ContractSafeCb cb prog gEnv ext Inv write c) :
    ContractSafeCb cb prog gEnv ext Inv write c (checkedOperandAPIs.contains c.fnName) := by
  intro v owned m os args s hinv hcb hpre hty hd hg hcall
  obtain ⟨hsafe, rest⟩ := core v owned m os args s hinv hcb hpre hty hd hg hcall
  refine ⟨?_, rest⟩
  split
  · rename_i covered
    refine ⟨hsafe, BinarySequencing.safe_of_noConflict hsafe ?_⟩
    simp [checkedOperandAPIs] at covered
    rcases covered with hv | hc | hw | hf | he | ht | hb | herror
    · rw [hv] at hcall
      exact BinarySequencing.noConflict_queryBlock hlib.prog_fns_zlibVersion hlib.prog_fnProtos_zlibVersion rfl rfl (by decide) hcall
    · rw [hc] at hcall
      exact compressBound_z_noConflict hlib.base hcall
    · rw [hw] at hcall
      exact compressBound_noConflict hlib.base hcall
    · rw [hf] at hcall
      exact zlibCompileFlags_noConflict hlib.base hcall
    · rw [he] at hcall
      exact BinarySequencing.noConflict_queryBlock hlib.prog_fns_gzeof hlib.prog_fnProtos_gzeof rfl rfl (by decide) hcall
    · rw [ht] at hcall
      exact BinarySequencing.noConflict_queryBlock hlib.prog_fns_gztell64 hlib.prog_fnProtos_gztell64 rfl rfl (by decide) hcall
    · rw [hb] at hcall
      exact BinarySequencing.noConflict_queryBlock hlib.prog_fns_gzbuffer hlib.prog_fnProtos_gzbuffer rfl rfl (by decide) hcall
    · rw [herror] at hcall
      exact BinarySequencing.noConflict_queryBlock hlib.prog_fns_gzerror hlib.prog_fnProtos_gzerror rfl rfl (by decide) hcall
  · exact hsafe

end Zlib.Proof
