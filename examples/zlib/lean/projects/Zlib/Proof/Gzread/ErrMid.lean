import Zlib.Proof.Gzread.ErrCongr

/-! # `gz_load` state facts independent of the return value (`Zlib.Proof.GzreadErrMid`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The return-value-independent part of `FrozenGzLoadPost` with `gw' = gw`. -/
structure GzLoadMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) (mf : Mem) (osf : OSState)
    (hv : BitVec 32) : Prop where
  rd : Sem.readVal prog.tags mf hb hoff (.int .u32) = some (.int .u32 hv)
  le : hv.toNat ≤ len.toNat
  rdbl : hv.toNat = 0 ∨ Readable mf (.ptr bb (Int64.ofNat bo)) hv.toNat
  por : ∀ bb' boff', Val.ptr bb (Int64.ofNat bo) = .ptr bb' boff' → PreservesOutsideRange m mf bb' boff' len.toNat
  ob : ∀ ob, gw.out? = some ob → (len.toNat = 0 ∨ PtrBlock (.ptr bb (Int64.ofNat bo)) ≠ some ob) →
      mf.blocks ob = m.blocks ob
  budle : ∀ rb, os.readBudget = some rb → ∃ rb', osf.readBudget = some rb' ∧ rb' ≤ rb
  flds : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags mf (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld
  sflds : ∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags mf (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld
  budS : os.readBudget.isSome = true → osf.readBudget.isSome = true
  step : GzReadStepPost prog gEnv m0 os0 m os gw
      (fun b => (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock (.ptr bb (Int64.ofNat bo)) = some b)) mf osf gw
  extra : GzLoadPostExtra prog m [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff] mf
  eff : OSLocalEffect m mf os osf (GzLoadFin.mrE gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False)
  foot : ∀ b, TouchesBlock (GzLoadFin.mrE gw.gzBid bb bo len hb hoff) b →
      b ∈ gw.ownedList ∨ (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock (.ptr bb (Int64.ofNat bo)) = some b)

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem mid (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    GzLoadMid prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv := by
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
  refine ⟨F.rd, F.le, Or.inr ⟨bb, Int64.ofNat bo, bblk', rfl, hbbm', ?_, fun i hi => ?_⟩, fun bb' boff' heq => ?_,
    fun ob hob hc => ?_, F.budle, fun fld hfld => ?_, fun fld hfld => ?_, F.eff.2.2.1, F.stepPost,
    fun gb bp ln hb' ho' ha => ?_, F.effE, fun b ht => ?_⟩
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
  · have hobne := F.out_ne_gz hob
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
  · rcases mrE_touch F ht with rfl | rfl | ⟨hl, rfl⟩
    · exact Or.inl F.gz_mem
    · by_cases hg : b = gw.gzBid
      · subst hg; exact Or.inl F.gz_mem
      · exact Or.inr (Or.inl ⟨hg, rfl⟩)
    · exact Or.inr (Or.inr ⟨hl, rfl⟩)

end GzLoadFin

end Zlib.Proof
