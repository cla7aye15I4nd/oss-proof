import Zlib.Proof.Gzread.Load.Post6

/-! # `gz_load` exit posts: `FrozenGzLoadPost` (`Zlib.Proof.GzreadLoadPost7`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem out_ne_gz (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {ob : BlockId}
    (hob : gw.out? = some ob) : ob ≠ gw.gzBid := by
  intro he; subst he
  have hnd := F.step.2.1.1
  simp only [GzWitness.ownedList] at hnd
  exact (List.nodup_cons.mp hnd).1 (by simp [hob])

theorem post (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof')
    (bud0 : hv.toNat = 0 → eof' ≠ 0 ∧ osf.readBudget = os.readBudget) :
    FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
      (.int .i32 0) mf osf := by
  have hbbe : bb ≠ os.errnoBlk := fun he => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  have hbbs : os.strerrorBlk ≠ some bb := fun hs => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
  obtain ⟨b1, o1, bblk, hp1, hbbm, _, _⟩ := F.wr
  cases hp1
  obtain ⟨bblk', hbbm', hbmeta⟩ := OSLocalEffect.some_of_some F.effE hbbm hbbe hbbs
  have hboN : (Int64.ofNat bo).toInt.toNat = bo := int64_ofNat_toInt_toNat (by have := F.bo_lt; omega)
  have hboI : (Int64.ofNat bo).toInt = (bo : Int) := by
    have := int64_ofNat_toInt_toNat (n := bo) (by have := F.bo_lt; omega)
    have hnn : 0 ≤ (Int64.ofNat bo).toInt := by
      change 0 ≤ (BitVec.ofNat 64 bo).toInt
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
      have := F.bo_lt; rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
    omega
  refine ⟨⟨⟨gw, .ptr bb (Int64.ofNat bo), len, .ptr hb hoff, hb, hoff, 0, hv, gw, rfl, rfl, rfl, Or.inl (by decide), F.rd,
    F.le, Or.inr ⟨bb, Int64.ofNat bo, bblk', rfl, hbbm', ?_, fun i hi => ?_⟩, fun bb' boff' heq => ?_, rfl, rfl, rfl,
    ?ob, fun h1 => absurd h1 (by decide), fun _ h0 => ⟨⟨eof', F.eof, (bud0 h0).1⟩, (bud0 h0).2⟩,
    fun _ hpos => F.budpos hpos, F.budle, fun fld hfld => ?_, fun fld hfld => ?_, F.eff.2.2.1, F.stepPost⟩,
    fun gb bp ln hb' ho' ha => ?_, gw, gw, .ptr bb (Int64.ofNat bo), len, hb, hoff, mrE gw.gzBid bb bo len hb hoff,
    fun _ => False, rfl, ?eff, ?foot⟩, gw, gw, .ptr bb (Int64.ofNat bo), len, hb, hoff, rfl, F.step,
    ⟨F.stepPost, mrE gw.gzBid bb bo len hb hoff, fun _ => False, ?eff, ?foot⟩, rfl, rfl, rfl, ?ob⟩
  · have hsz : bo + len.toNat ≤ bblk.size := by
      obtain ⟨_, _, blkw, hpw, hbw, _, hin⟩ := F.wr
      cases hpw; rw [hbbm] at hbw; cases hbw
      simp only [Mem.inBounds, hboN, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.2
    exact inBounds_ofNat (Nat.le_trans (Nat.add_le_add_left F.le bo) (by rw [hbmeta.1]; exact hsz)) (by have := F.bo_lt; omega)
  · rw [hboN]; exact F.conc bblk' hbbm' i hi
  · cases heq
    refine ⟨fun blk hblk => ?_, fun blk hblk => ?_⟩
    · rw [hbbm] at hblk; cases hblk
      exact ⟨bblk', hbbm', hbmeta.1, hbmeta.2.1, hbmeta.2.2.1, hbmeta.2.2.2.1, hbmeta.2.2.2.2⟩
    · rw [hbbm] at hblk; cases hblk
      refine ⟨bblk', hbbm', fun i hi => ?_⟩
      by_cases ht : TouchesBlock (mrE gw.gzBid bb bo len hb hoff) bb
      · obtain ⟨blk2, hb2, _, hbytes⟩ := F.effE.2.2.2.2.2.1 bb bblk hbbm hbbe (Or.inl ht) id (fun hs => absurd hs hbbs)
        rw [hbbm'] at hb2; cases hb2
        refine hbytes id i (fun hin => ?_)
        have hm := F.inMut_bb hin
        rw [hboI] at hi
        rcases hi with hi | hi
        · omega
        · have h2 : bo + len.toNat ≤ i := by exact_mod_cast hi
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hm.2 h2)
      · have := (F.effE.2.2.2.2.1 bb (by simp [hbbm]) ht id id hbbe (fun hs => absurd hs hbbs)).trans hbbm
        rw [hbbm'] at this; cases this; rfl
  case ob =>
    intro ob hob hc
    have hobne := F.out_ne_gz hob
    have hobhb : ob ≠ hb := fun he => F.hout ob hob he.symm
    have hown : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hob]
    have hnt : ¬ TouchesBlock (mrE gw.gzBid bb bo len hb hoff) ob := fun ht => by
      rcases mrE_touch F ht with h1 | h1 | ⟨hl, h1⟩
      · exact hobne h1
      · exact hobhb h1
      · subst h1; rcases hc with h0 | h0
        · exact absurd h0 (Nat.pos_iff_ne_zero.mp hl)
        · exact h0 rfl
    obtain ⟨oblk, hobm, _⟩ := F.step.2.1.owned_heap ob hown
    exact (F.effE.2.2.2.2.1 ob (by simp [hobm]) hnt id id
      (by rw [F.step.1.2.2.errnoBlkEq]; exact (F.step.2.2.2.1 ob hown).2)
      (fun hs => absurd (F.step.2.2.2.2.1 ob hs).1 (fun h => h hown))).trans rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    rcases hfld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact F.gzf (by gz_schema_field_tac) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    rcases hfld with rfl | rfl | rfl | rfl
    all_goals exact F.strmf (by gz_schema_field_tac)
  · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    obtain ⟨rfl, ⟨rfl, rfl⟩, -, rfl, rfl⟩ := ha
    refine ⟨fun fld hfld => ?_, fun hne => F.have_ne hne, fun h0 e he hne => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
      rcases hfld with rfl | rfl
      · exact F.xf (F.step.1.1.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide) (by rw [sizeofTy_ptr]; decide)
      · exact F.xf (F.step.1.1.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
          (by rw [← sizeofTy_unqual]; change 16 + sizeofTy _ (.int .i64) ≤ 24; rw [sizeofTy_int]; decide)
    · rw [F.eof] at he; cases he
      rw [F.again, F.extraeof h0 hne]
  case eff =>
    exact (F.effE.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h.elim)).congr_freed
      (fun _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1⟩)
  case foot =>
    intro b hb2
    rcases hb2 with ht | hf
    · rcases mrE_touch F ht with rfl | rfl | ⟨hl, rfl⟩
      · exact Or.inl F.gz_mem
      · by_cases hg : b = gw.gzBid
        · subst hg; exact Or.inl F.gz_mem
        · exact Or.inr (Or.inr (Or.inl ⟨hg, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hl, rfl⟩))
    · exact hf.elim

end GzLoadFin

end Zlib.Proof
