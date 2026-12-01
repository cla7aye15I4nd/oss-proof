import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp3.Spec Nghttp3.Version

private def answer (n : BitVec IntKind.i32.bits) : Val :=
  if n.toInt > 0x01135a then .null else .ptr 1 0

private theorem body (prog : Prog) (n : BitVec IntKind.i32.bits)
    (lookup : (prog.fnStatics "nghttp3_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) versionTU_fn_nghttp3_version
      (annotateCStmt {} versionTU_fn_nghttp3_version.body)
      (fun _ _ args => args = [.int .i32 n])
      (fun m _ _ rv m' _ => rv = answer n ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [versionTU_fn_nghttp3_version, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [lookup]
  rw [show (BitVec.ofInt IntKind.i32.bits 70490).toInt = (70490 : Int) from rfl]
  by_cases h : n.toInt > 70490 <;> simp_all [answer, IntKind.bits]

theorem safety : Goal.safety := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os n
  have contracts : Nghttp3.allContracts = [nghttp3_version_contract] := rfl
  rw [contracts, List.mem_singleton] at hc
  subst c
  obtain ⟨hf, hp, lookup, info⟩ := init_facts hi
  have hc : ∃ s, callState prog env m os "nghttp3_version" [.int .i32 n] = some s := by
    unfold callState
    rw [hp]
    exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hc
  refine ⟨s, hcall, ?_⟩
  have wp := WPTerm.callState_of_vcFn (fn := versionTU_fn_nghttp3_version) hf hp rfl
    (erase_annotateCStmt {} _) (fun p h => by
      change p ∈ [⟨"least_version", .int .i32⟩] at h
      rw [List.mem_singleton] at h
      subst p
      rfl)
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by
      rw [h.1]
      unfold answer
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
    (body prog n lookup) (by rfl) (fun pv h => by
      change pv ∈ [(⟨"least_version", .int .i32⟩, .int .i32 n)] at h
      rw [List.mem_singleton] at h
      subst pv
      exact ⟨n, rfl⟩) rfl hcall
  refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨rfl, unchanged⟩ := wp.post hr
  have kept' : GlobalsKept os0.errnoBlk m0 m' :=
    fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)
  refine ⟨?_, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b), kept'⟩
  · unfold answer
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨1, versionTy, lookup, rfl⟩
  change VersionResult prog.tags m' (Int32.ofBitVec n) (answer n)
  unfold VersionResult answer
  change (if n.toInt > 70490 then _ else _)
  split <;> rename_i h
  · simp
  · simpa [h] using info m' kept'

end Nghttp3.Proof
