import Zlib.Proof.Gzwrite.DirE
import Zlib.Proof.Gzwrite.Comp.MainC

/-! # The direct-mode invariant at loop entry (`Zlib.Proof.GzwriteDirRefl`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_int64_eq_ofNat_toNat {o : Int64} (h : 0 ≤ o.toInt) : o = Int64.ofNat o.toInt.toNat := by
  apply Int64.toInt_inj.mp
  have hlt := Int64.toInt_lt o
  have : (Int64.ofNat o.toInt.toNat).toInt = (o.toInt.toNat : Int) := by
    change (BitVec.ofNat 64 o.toInt.toNat).toInt = _
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [this]; omega

/-- The step precondition (relaxed) after the optional `gz_init`. -/
theorem gzw_comp_after_init_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) :
    ∃ gwX, gwX.gzBid = gw.gzBid ∧ GzWriteStepPreCore false prog gEnv m0 os0 m1 os1 gwX := by
  obtain ⟨gwP, flP, hargsP, hpP, _⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  rcases hc1 with ⟨_, rfl, rfl⟩ | ⟨_, rv, hpo, _⟩
  · exact ⟨gwP, hgP, hpP⟩
  · obtain ⟨_, gwb, gwb', hargsb, hfz⟩ := hpo
    have hgb : gwb.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
    exact ⟨gwb', hfz.1.2.2.2.1.trans hgb, gzw_pre_of_post hfz.1⟩

theorem gzw_dirPt_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hpre : GzWriteStepPreCore false prog gEnv m0 os0 m os gw) :
    GzDirPt prog os0 gw.gzBid m := by
  obtain ⟨hlib, inv, _, hfresh, _, _⟩ := hpre
  obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
  obtain ⟨eblk, heb, hes, hea, hep, _⟩ := hlib.2.2.errnoValid
  rw [hlib.2.2.errnoBlkEq] at heb
  exact ⟨gzState_to_structAt_empty h inv.2.1 hpath, gzw_strm_structAt h inv,
    (hfresh _ (by simp [GzWitness.ownedList])).2, eblk, heb, hes, hea, hep⟩

theorem gzw_dirInvE_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) :
    GzDirInvE prog os0 gw.gzBid flush m1 os1 m1 os1 := by
  obtain ⟨gwX, a, hgX, _, _, hav⟩ := gzw_comp_after_init hpre hsz hc1
  obtain ⟨gwY, hgY, hpY⟩ := gzw_comp_after_init_pre hpre hc1
  have hPt := gzw_dirPt_of_pre h hpY
  rw [hgY] at hPt
  rcases hc1 with ⟨hne, rfl, rfl⟩ | ⟨h0, rv, hpo, hrv⟩
  · by_cases ha : a = 0
    · subst ha; exact Or.inr ⟨rfl, rfl, hPt, hav⟩
    refine Or.inl ⟨?_, a, hav, ha⟩
    obtain ⟨gwP, flP, hargsP, hpP, _, _, hcase⟩ := hpre
    have hgP : gwP.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
    rw [← hgP] at hav hsz ⊢
    rcases hcase with h00 | ⟨sz0, nI, aI, hsz0, _, hni0, hav0, hrd, hdisj⟩
    · rw [hsz] at h00; cases h00; exact absurd rfl hne
    rw [hav] at hav0; cases hav0
    rcases hrd with h00 | ⟨ib, off, iblk, hnI, hib, hbnd, _⟩
    · exact absurd h00 ha
    subst hnI
    obtain ⟨hlib, inv, _, hfresh, hsv, _⟩ := hpP
    have inv0 := inv
    obtain ⟨_, _, ⟨_, _, _, hpath⟩, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, _⟩ := inv0
    simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    obtain ⟨hoff0, hle⟩ := hbnd
    have hoff := gzw_int64_eq_ofNat_toNat hoff0
    have hok_g := gzStateLayoutOK_of_init h
    have hok_z := zStreamLayoutOK_of_init h
    have hSg := (gzState_to_structAt_empty h inv.2.1 hpath).withField
      (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f2).2.2
    have hni' : readField? prog.tags m1 (.ptr gwP.gzBid 136) "z_stream_s" "next_in" =
        some (.ptr ib (Int64.ofNat off.toInt.toNat)) := by rw [hni0, ← hoff]
    obtain ⟨hlt, hrva⟩ := readVal_u32_of_readNatField?_schema hok_z rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl hav
    have hSz := ((gzw_strm_structAt h inv).withField (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (readVal_of_readField?_schema hok_z rfl (by gz_schema_field_tac) hni')).withField
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) hrva
    have hpb : PtrBlock (Val.ptr ib off) = some ib := rfl
    obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
    have heq := hlib.2.2.errnoBlkEq
    rw [heq] at heb
    refine ⟨_, ib, off.toInt.toNat, a, ⟨_, _, iblk, eblk, hSg, by simp only [FieldVals.set]; exact rfl, hSz,
      by simp only [FieldVals.set]; exact rfl, by simp only [FieldVals.set]; exact rfl, hlt, hib, by omega,
      fun e => hdisj ib hpb (Or.inl e), fun e => hdisj ib hpb (Or.inr (Or.inr (Or.inr (Or.inl (e.trans heq.symm))))),
      (hfresh _ (by simp [GzWitness.ownedList])).2, heq, heb, hes, hea, hep, by rw [hek]; decide,
      fun old ho => ?_, fun _ _ _ => rfl, Nat.le_refl _, fun blk1 hb1 => ⟨blk1, hb1, BlockMetaEq.refl _, fun _ _ _ => rfl⟩,
      fun blk1 hb1 => ⟨blk1, hb1, BlockMetaEq.refl _, id⟩, ⟨again, f6⟩, ⟨off.toInt.toNat, a, hni', hav, rfl, Nat.le_refl _⟩⟩,
      rfl⟩
    obtain ⟨h1, _, h3, sblk, hsb, hsk, _⟩ := hsv old ho
    exact ⟨fun e => h1 (by rw [e]; simp [GzWitness.ownedList]), fun e => h3 (e.trans heq.symm), sblk, hsb,
      by rw [hsk]; decide⟩
  · -- after `gz_init`: `avail_in = 0`
    obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, _, _, _, hok⟩, _⟩ := hpo
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hr0 : r.toInt = 0 := by
      rcases hr with e | e
      · exact e
      · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (e.trans (by decide))) hrv
    obtain ⟨hav0, _⟩ := hok hr0
    rw [hsta.2.2.2.1.trans hga] at hav0
    exact Or.inr ⟨rfl, rfl, hPt, hav0⟩

end Zlib.Proof
