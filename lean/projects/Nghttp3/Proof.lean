import Nghttp3.Proof.Errors
import Nghttp3.Proof.PoolCast
import C99.Proof.LP64
import VCGen.AutoCore

namespace Nghttp3.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp3.Spec Nghttp3.Version Nghttp3.Debug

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

private theorem debug_body (prog : Prog) (arg : Val) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) debugTU_fn_nghttp3_set_debug_vprintf_callback
      (annotateCStmt {} debugTU_fn_nghttp3_set_debug_vprintf_callback.body)
      (fun _ _ args => args = [arg])
      (fun m _ _ rv m' _ => rv = .void ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args typed _ hargs
  subst args
  have harg := typed _ (List.Mem.head (as := []))
  change arg = .null ∨ ∃ sym, arg = .fnPtr sym at harg
  have definedArg : arg ≠ .undef := by
    rcases harg with h | ⟨sym, h⟩ <;> subst arg <;> intro h <;> cases h
  dsimp only [debugTU_fn_nghttp3_set_debug_vprintf_callback, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  exact ⟨definedArg, fun _ => rfl⟩

private theorem strict_safety : Goal.forSemantics (fun p => Safe p strict Libc.ExtStep)
    (fun p => TerminatesSafely p strict Libc.ExtStep) (fun p => Star (Step p strict Libc.ExtStep)) := by
  refine ⟨init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os args hlen hty hpre
  have groups : c ∈ [nghttp3_version_contract, nghttp3_set_debug_vprintf_callback_contract] ∨
      c ∈ Nghttp3.Err.errTUContracts := List.mem_append.mp hc
  rcases groups with hc | hc
  case inr =>
    obtain ⟨params, distinct⟩ := error_params c hc
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (by simpa [params] using hlen)
    obtain ⟨x, rfl⟩ := hty (.int .i32) arg (by rw [params]; exact List.Mem.head (as := []))
    obtain ⟨s, hs, wp⟩ := error_calls hi c hc m os x
    refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨typed, post, preserved⟩ := wp.post hr
    refine ⟨fun eq => (distinct eq).elim, typed, post, preserved.mono (fun _ h => False.elim h), ?_⟩
    intro b blk hb hne hk
    have prior := kept b blk hb hne hk
    exact (preserved.1 b (by simp [prior]) (by intro h; exact h)).trans prior
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨n, rfl⟩ := hty (.int .i32) arg (List.Mem.head (as := []))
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
    refine ⟨fun _ => ?_, ?_, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b), kept'⟩
    · unfold answer
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨1, versionTy, lookup, rfl⟩
    · unfold answer
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩
    change VersionResult prog.tags m' (Int32.ofBitVec n) (answer n)
    unfold VersionResult answer
    change (if n.toInt > 70490 then _ else _)
    split <;> rename_i h
    · simp
    · simpa [h] using info m' kept'

  · obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨hf, hp⟩ := debug_link hi
    let fn := debugTU_fn_nghttp3_set_debug_vprintf_callback
    have ht := hty _ _ (List.Mem.head (as := []))
    have hcall : ∃ s, callState prog env m os "nghttp3_set_debug_vprintf_callback" [arg] = some s := by
      unfold callState
      rw [hp]
      exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have wp := WPTerm.callState_of_vcFn (fn := fn) hf hp rfl (erase_annotateCStmt {} _)
      (fun p h => by rw [show fn.params = [_] from rfl, List.mem_singleton] at h; subst p; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
      (debug_body prog _) (by rfl)
      (fun pv h => by rw [show fn.params.zip _ = [_] from rfl, List.mem_singleton] at h; subst pv; exact ht)
      rfl hcall
    refine ⟨wp.safe, wp.terminatesSafely, ?_⟩
    intro rv m' os' hr
    obtain ⟨rfl, unchanged⟩ := wp.post hr
    have distinct : nghttp3_set_debug_vprintf_callback_contract.fnName ≠ "nghttp3_version" := by decide
    refine ⟨fun h => (distinct h).elim, rfl, ?_, FramePreserved.of_unchanged (fun b _ => unchanged b),
      fun b blk hb hne hk => (unchanged b).trans (kept b blk hb hne hk)⟩
    exact hpre

theorem safety : Goal.safety := by
  refine ⟨strict_safety.1, ?_⟩
  intro gb sb str eb prog env m0 os0 hi c hc m kept os args len typed pre
  obtain ⟨s, call, safe, term, post⟩ :=
    strict_safety.2 gb sb str eb prog env m0 os0 hi c hc m kept os args len typed pre
  exact ⟨s, call, LP64.safe_of_strict safe, LP64.terminates_of_strict term,
    fun rv m' os' reach => post rv m' os' ((LP64.reaches_iff safe).mp reach)⟩

end Nghttp3.Proof
