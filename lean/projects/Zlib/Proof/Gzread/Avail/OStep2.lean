import Zlib.Proof.Gzread.Avail.OStep

/-! # `gz_avail`: `GzAvailOStep` (`Zlib.Proof.GzreadAvailOStep2`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_ostep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} :
    GzAvailOStep prog gEnv m0 os0 m os := by
  intro gw bid inBid A mm hstep ⟨sz, hszf, hszpos⟩ hin_f ⟨hle, base, hba, hmut, hcb⟩
  have hslot : StackSlotExt [bid] m (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32)))
      (max 1 (alignofTy prog.tags (.int .u32))) .rw .stack base (fun _ => .undef) (of_eq_true (decl_sz_int _ _))
      (of_eq_true (decl_al_int _ _)) hba) :=
    ⟨Nat.le_trans hle (Nat.le_succ _), fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact m.fresh _ hle,
      fun b hb => allocAt_blocks_ne m bid hle _ _ .rw .stack base _ _ _ hba (by simpa using hb),
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact Nat.lt_succ_self _,
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩⟩
  have hstep1 := hslot.gzReadStepPreCore hstep
  obtain ⟨hlib1, hinv1, hmode1, hfresh, hstr1, hsafe1⟩ := hstep1
  -- the `in` block is `gw.in?`
  rcases hstep.2.1 with ⟨hnd, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, inBid0, _, _, inBlk, _, hinw, _, _, hin_m, hin_k, _, _, _, hin_f0, _⟩ := hread ⟨hszpos, hm7⟩
  rw [hin_f] at hin_f0; cases hin_f0
  have hinmem : inBid ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
  have hin0 : (m0.blocks inBid).isNone = true := (hfresh inBid hinmem).1
  have hine : inBid ≠ os.errnoBlk := by rw [hlib1.2.2.errnoBlkEq]; exact (hfresh inBid hinmem).2
  have hbne : bid ≠ inBid := fun he => by rw [← he, m.fresh bid hle] at hin_m; cases hin_m
  have hgzne : gw.gzBid ≠ inBid := (gw_owned_other_ne hnd (b := inBid) (by simp [hinw])).2.1.symm
  have hkeep : ∀ b, b ≠ inBid → mm.blocks b = _ := fun b hb => hmut.2.1 b hb
  have hlibmm : LibGlobalsOk prog gEnv m0 os0 mm os := ⟨hlib1.1, hlib1.2.1, ⟨fun b hm0 hne => (hkeep b (fun he => by
      rw [he] at hm0; cases h0 : m0.blocks inBid <;> simp_all)).trans (hlib1.2.2.roGlobals b hm0 hne),
    hlib1.2.2.errnoBlkEq, by rw [hkeep _ (Ne.symm hine)]; exact hlib1.2.2.errnoValid, fun _ h => h.elim,
    fun _ _ h => h.elim, fun _ _ h => nomatch h⟩⟩
  have hinvmm := GzStateInvBase.congr_inbuf hinw (fun b _ hb => hkeep b hb)
      (fun blk1 hb1 => by
        obtain ⟨blk2, hb2, hmeta, hbytes⟩ := hmut.2.2 blk1 hb1
        obtain ⟨blk3, hb3, _, _, _, _, hcon⟩ := hcb
        rw [hb2] at hb3; cases hb3
        refine ⟨blk2, hb2, hmeta.2.2.2.1, hmeta.2.2.1, hmeta.1, hmeta.2.1, fun i ⟨u, hu⟩ => ?_⟩
        by_cases hi : i < A
        · exact hcon i (Nat.zero_le _) hi
        · exact ⟨u, by rw [hbytes i (Or.inr (by omega)), hu]⟩)
      hmode1
      (fun b blk hb hk _ => hkeep b (fun he => by
        subst he; obtain ⟨blk', hb', hk', _⟩ := hinv1.owned_heap _ hinmem; rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'))
      hinv1
  have hmodemm : readIntField? prog.tags mm (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [readIntField?_congr_block prog.tags (hkeep _ hgzne)]; exact hmode1
  have hstrmm : OsStrerrorValid m0 mm os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨hnd', h0, hne, blk, hblk, hk, hp⟩ := hstr1 b hb
    exact ⟨hnd', h0, hne, blk, (hkeep b (fun he => hnd' (he ▸ hinmem))).trans hblk, hk, hp⟩
  have hbb := (hkeep _ hbne).trans (allocAt_blocks_eq m bid hle _ _ .rw .stack base (fun _ => .undef) _ _ hba)
  refine ⟨⟨hlibmm, hinvmm, hmodemm, hfresh, hstrmm, GzStrmMsgSafe.congr_block (hkeep _ hgzne) rfl hsafe1⟩, ⟨bid, 0, _, rfl, hbb, rfl, ?_, ?_⟩, _, hbb, rfl⟩
  · simp [Mem.inBounds]; exact Nat.le_max_right _ _
  · simp only [alignofTy_int] at hba
    have h4 : max 1 IntKind.u32.align = IntKind.u32.align := by decide
    rw [h4] at hba
    simp [Mem.isAligned]
    exact ⟨by decide, hba⟩

end Zlib.Proof
