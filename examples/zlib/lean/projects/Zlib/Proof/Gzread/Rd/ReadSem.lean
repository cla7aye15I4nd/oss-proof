import Zlib.Proof.Gzread.Rd.ReadVC2

/-! # `gz_read`: semantic lemmas for the early `return 0` after a failed `gz_skip`
(`Zlib.Proof.GzreadRdReadSem`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_slot {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0) :
    StackSlotExt [bid] m (allocAt m bid hle sz al .rw .stack base init hsz hal hba) where
  next_le := Nat.le_trans hle (Nat.le_succ _)
  abs_clean := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact m.fresh bid hle
  agree := fun b hb => by
    simp only [List.mem_singleton] at hb
    exact allocAt_blocks_ne m bid hle sz al .rw .stack base init hsz hal hba hb
  lt_next := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact Nat.lt_succ_self bid
  is_stack := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩

/-- A step post with no extra modified block holds with any extra set. -/
theorem gzrd_frozenStep_extraMono {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {X : BlockSet}
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw X m' os' gw' := by
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  refine ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, ?_,
    StackPostPreserved.mono (fun _ h => h.elim) hspp, hnhl, hsafe⟩, mr, mb, heff, fun b hb => ?_⟩
  · refine ⟨fun b hs hna => hfp.1 b hs (fun hS => hna ?_), fun b blk hn hs hna => hfp.2 b blk hn hs (fun hS => hna ?_)⟩
    · rcases hS with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact h.elim
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hS with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact h.elim
      · exact Or.inr (Or.inr (Or.inr h))
  · rcases hmod b hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact h.elim

/-- A block disjoint from the owned blocks, `errno` and the `strerror` buffer keeps its bytes. -/
theorem gzrd_preserves_of_step {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {X : BlockSet} {bb : BlockId} {boff : Int64} {len : Nat}
    (F : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw X m' os' gw')
    (hdj : DisjointFrom (.ptr bb boff) (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b))
    (hX : ¬ X bb) : PreservesOutsideRange m m' bb boff len := by
  have hd : ¬ (bb ∈ gw.ownedList ∨ bb = os.errnoBlk ∨ os.strerrorBlk = some bb) := hdj bb rfl
  cases hmb : m.blocks bb with
  | none =>
    exact ⟨fun blk (hb : m.blocks bb = some blk) => (by rw [hmb] at hb; cases hb),
      fun blk (hb : m.blocks bb = some blk) => (by rw [hmb] at hb; cases hb)⟩
  | some blk =>
    have hS : (m.blocks bb).isSome = true := by rw [hmb]; rfl
    have hnew := F.1.2.2.2.2.2.2.2.1
    have hstr2 := F.1.2.2.2.2.2.2.2.2.2.1
    have hfp := F.1.2.2.2.2.2.2.2.2.2.2.1
    have heq : m'.blocks bb = m.blocks bb := hfp.1 bb hS (fun hA => by
      rcases hA with h | h | h | h | h | h
      · exact hd (Or.inl h)
      · by_cases h0 : bb ∈ gw.ownedList
        · exact hd (Or.inl h0)
        · have := hnew bb h h0; rw [hmb] at this; cases this
      · exact hX h
      · exact hd (Or.inr (Or.inl h))
      · exact hd (Or.inr (Or.inr h))
      · rcases hstr2 bb h with h1 | h1
        · exact hd (Or.inr (Or.inr h1))
        · rw [hmb] at h1; cases h1)
    refine ⟨fun blk' (hb : m.blocks bb = some blk') => ⟨blk', by rw [heq]; exact hb, rfl, rfl, rfl, rfl, rfl⟩,
      fun blk' (hb : m.blocks bb = some blk') => ⟨blk', by rw [heq]; exact hb, fun _ _ => rfl⟩⟩

/-- `return 0` right after a failed `gz_skip` (inside `gz_read`, the slot `n` in block `bid`). -/
theorem gzrd_readPost_afterSkipFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mA m2 : Mem} {os os2 : OSState} {gw gw2 : GzWitness} {bufPtr : Val} {len : BitVec 64} {bid : BlockId}
    (hslot : StackSlotExt [bid] m mA)
    (hpre : GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
    (hstA : GzReadStepPre prog gEnv m0 os0 m os gw)
    (T : GzStateInv prog.tags gEnv mA gw → GzStateInv prog.tags gEnv m2 gw2)
    (B1 : ∀ rb, os.readBudget = some rb → ∃ rb', os2.readBudget = some rb' ∧ rb' ≤ rb)
    (B2 : os.readBudget.isSome = true → os2.readBudget.isSome = true)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 mA os gw (fun _ => False) m2 os2 gw2) :
    FrozenGzReadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] (.int .u64 0)
      (m2.freeStack [bid]) os2 := by
  intro gwX bufX lenX hX hsX
  obtain ⟨gwP, bufP, lenP, hargsP, hstP, hw, hdj⟩ := hpre
  have e1 := hargsP.symm.trans hX
  simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, and_true, true_and] at e1
  obtain ⟨e1a, rfl, rfl⟩ := e1
  have hX' := hX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX'
  have e := GzStateInvBase.gzr_witness_unique hstA.2.1 hsX.2.1 hX'.1 hstA.2.2.1
  subst e
  have e2 := GzStateInvBase.gzr_witness_unique hstP.2.1 hstA.2.1 e1a hstP.2.2.1
  subst e2
  obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack bid (List.mem_singleton.mpr rfl)
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hstk : ∀ x ∈ [bid], ∀ b0, mA.blocks x = some b0 → b0.kind = .stack → m2.blocks x = some b0 :=
    fun x _ b0 hb hk => (hspp.2 x b0 hb hk).1 id
  have hfs : m2.freeStack [bid] = dropBlks m2 [bid] :=
    gzAv_freeStack_single (hstk bid (List.mem_singleton.mpr rfl) sblk hsb hsk) hsk
  rw [hfs]
  have FD := F.drop hslot hstk hstP.1
  refine ⟨0, gw2, rfl, Nat.zero_le _, fun hi => hslot.drop_gzStateInvBase hstk (T (hslot.mono_gzStateInv hi)),
    Or.inl rfl, fun bb boff hbp => ?_, B1, B2, gzrd_frozenStep_extraMono FD⟩
  subst hbp
  exact gzrd_preserves_of_step FD (fun b hb => hdj b hb) (fun h => h)

end Zlib.Proof.GzreadRd
