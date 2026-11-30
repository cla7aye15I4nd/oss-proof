import Zlib.Proof.Gzread.Dc.TailY

/-! # `gz_decomp` (4): `GzdTailObl` from an exit state (`Zlib.Proof.GzreadDcTailZ`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_meta_trans {a b c : Block} (h1 : BlockMetaEq a b) (h2 : BlockMetaEq b c) : BlockMetaEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem gzd_heap_meta {m m' : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (hb' : m'.blocks b = some blk') (hmeta : BlockMetaEq blk blk') (hh : HeapRwBlock m b 248 8) :
    HeapRwBlock m' b 248 8 := by
  obtain ⟨blk0, h0, hk, hp, hs, ha⟩ := hh
  rw [hb] at h0; cases h0
  exact ⟨blk', hb', hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp, hmeta.1 ▸ hs, hmeta.2.1 ▸ ha⟩

theorem gzd_tailObl_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout2 : Nat}
    (hX : GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout2)
    (hhow2 : ∃ hw, readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "how" = some hw ∧ (hw = 0 ∨ hw = 2))
    {r : BitVec 32}
    (hP0 : r.toInt = 0 → had - aout2 = 0 → GzdEofCl prog.tags gw.gzBid m2 ∨
      (readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∧ GzdBudCl prog.tags m os gw m2 os2))
    (hP1 : r.toInt = 1 → had - aout2 = 0 → GzdBudCl prog.tags m os gw m2 os2) :
    GzdTailObl (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) (.int .i32 r) m2 os2 := by
  have hX0 := hX
  obtain ⟨S2, F2, hao, hle, hno, _, hpor, hdj, _, _, _, _, _, _, _, _⟩ := hX
  have hg2 : gw2.gzBid = gw.gzBid := F2.1.2.2.1
  have hgzown : gw2.gzBid ∈ gw2.ownedList := by simp [GzWitness.ownedList]
  have hne : gw.gzBid ≠ os2.errnoBlk := by rw [← hg2, S2.1.2.2.errnoBlkEq]; exact (S2.2.2.2.1 _ hgzown).2
  have hheap := S2.2.1.2.1
  obtain ⟨_, _, _, hpath⟩ := S2.2.1.2.2.1
  rw [hg2] at hheap hpath
  obtain ⟨gzb, hgzb, _⟩ := id hheap
  have hfs : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true FieldVals.empty := by
    simpa using gzState_x_member (gzState_to_structAt_empty h hheap hpath) (gzFileLayoutOK_of_init h)
  obtain ⟨hao32, _⟩ := gzd_readU32_strm h (Or.inr rfl) hao
  have hhad : had < 2 ^ 32 := hE.2.2.2.2.2.2.1
  obtain ⟨_, _, oblk, hope, hoblk, _, hoin⟩ := hE.2.2.2.2.2.2.2.1
  simp only [Val.ptr.injEq] at hope
  obtain ⟨rfl, rfl⟩ := hope
  simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hoin
  have hoff0 : 0 ≤ ooff.toInt := hoin.1
  have htn : (ooff.toInt.toNat : Int) = ooff.toInt := Int.toNat_of_nonneg hoin.1
  have hbnd : ooff.toInt + had ≤ (oblk.size : Int) := by have := hoin.2; omega
  have hent : 0 ≤ ooff.toInt ∧ ooff.toInt + had < 2 ^ 63 := by
    have := oblk.sizeLt; unfold ptrDiffLimit at this; omega
  have e1 : (Int64.ofInt (ooff.toInt + ((had - aout2 : Nat) : Int))).toInt = ooff.toInt + ((had - aout2 : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨oblk2, hob2, hos2, _⟩ := hpor.1 oblk hoblk
  have hobne : ob ≠ gw.gzBid := fun e => hdj (Or.inl (e.trans hg2.symm))
  refine ⟨r, aout2, FieldVals.empty, ob, Int64.ofInt (ooff.toInt + ((had - aout2 : Nat) : Int)), rfl, hao32, hle, hhad,
    hfs, fun m3 hfs3 hmut3 => ?_⟩
  have hmut3' : MemMutRange m2 m3 gw.gzBid 0 4 := hmut3
  obtain ⟨b3, hb3, hm3⟩ := gzd_mut_meta hmut3' hgzb
  refine ⟨(gzd_mut_zs h hmut3' hgzb hne (by decide) "next_out").trans hno, oblk2,
    (hmut3'.2.1 ob hobne).trans hob2, by simp only [gzdCtxOf]; rw [e1]; omega,
    by simp only [gzdCtxOf]; rw [e1, hos2]; omega, fun m4 hfs4 hmut4 => ?_⟩
  have hmut4' : MemMutRange m3 m4 gw.gzBid 8 16 := hmut4
  obtain ⟨b4, hb4, hm4⟩ := gzd_mut_meta hmut4' hb3
  have hheap4 := gzd_heap_meta hgzb hb4 (gzd_meta_trans hm3 hm4) hheap
  have hpath4 : readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw2.pathBid 0) :=
    (gzd_mut_gs h hmut4' hb3 hne (by decide)).trans ((gzd_mut_gs h hmut3' hgzb hne (by decide)).trans hpath)
  have hsat4 := gzState_to_structAt_empty h hheap4 hpath4
  have hZS4 : ∀ fld, readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
    (gzd_mut_zs h hmut4' hb3 hne (by decide) fld).trans (gzd_mut_zs h hmut3' hgzb hne (by decide) fld)
  have hGS4 : ∀ {fld}, fld ≠ "x" → readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld := fun hx =>
    (gzd_mut_gs_exc h hmut4' hb3 hne "x" (by decide) hx).trans (gzd_mut_gs_exc h hmut3' hgzb hne "x" (by decide) hx)
  have hblk4 : ∀ b, b ≠ gw.gzBid → m4.blocks b = m2.blocks b := fun b hb => (hmut4'.2.1 b hb).trans (hmut3'.2.1 b hb)
  have hgzm4 : ∀ blk, m2.blocks gw.gzBid = some blk → ∃ blk', m4.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨b4, hb4, gzd_meta_trans hm3 hm4⟩
  have E4 : OSLocalEffect m2 m4 os2 os2 [(gw.gzBid, 0, 4), (gw.gzBid, 8, 16)] (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    gzd_tail_eff (gzd_tail_eff (gzd_tail_eff0 m2 os2 _) hmut3' (by rw [hgzb]; rfl) (by simp)) hmut4'
      (by rw [hb3]; rfl) (by simp)
  have honly4 : ∀ r ∈ [(gw.gzBid, 0, 4), (gw.gzBid, 8, 16)], r.1 = gw.gzBid := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl
  obtain ⟨j0, hj0, hj0r⟩ := gzd_junk_range S2.2.1 S2.2.2.1
  rw [hg2] at hj0
  have hjunk4 : ∃ j, readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1 :=
    ⟨j0, by rw [gzd_readInt_congr (hGS4 (by decide))]; exact hj0, hj0r⟩
  have hhow4 : ∃ hw, readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some hw ∧ (hw = 0 ∨ hw = 2) := by
    obtain ⟨hw, h1, h2⟩ := hhow2; exact ⟨hw, by rw [gzd_readInt_congr (hGS4 (by decide))]; exact h1, h2⟩
  have hfs4' : StructAt prog.tags m4 gw.gzBid 0 gzFileSchema true
      ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 (had - aout2)))).set "next"
        (.ptr ob (Int64.ofInt ((Int64.ofInt (ooff.toInt + ((had - aout2 : Nat) : Int))).toInt -
          ((had - aout2 : Nat) : Int))))) := hfs4
  have hhave4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some (had - aout2) :=
    gzd_readNat_u32_set (by omega) hfs4' (by rw [FieldVals.set_ne _ _ (by decide)]; exact FieldVals.set_self _ _ _)
  have hnext4 : readField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob ooff) := by
    rw [gzL_structAt_readField? hfs4' rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
      (FieldVals.set_self _ _ _)]
    rw [e1, show ooff.toInt + ((had - aout2 : Nat) : Int) - ((had - aout2 : Nat) : Int) = ooff.toInt by omega,
      int64_ofInt_toInt_self]
  have hpos4 : readField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" :=
    (gzd_mut_gf h hmut4' hb3 hne (by decide)).trans (gzd_mut_gf h hmut3' hgzb hne (by decide))
  refine ⟨FieldVals.empty, hsat4, fun hr1 m5 hs5 hmut5 m6 hs6 hmut6 => ?_, fun hr1 hr0 => ?_, fun hr0 => ?_⟩
  · have hmut5' : MemMutRange m4 m5 gw.gzBid 68 72 := hmut5
    have hmut6' : MemMutRange m5 m6 gw.gzBid 72 76 := hmut6
    obtain ⟨b5, hb5, hm5⟩ := gzd_mut_meta hmut5' hb4
    obtain ⟨b6, hb6, hm6⟩ := gzd_mut_meta hmut6' hb5
    have hs6' : StructAt prog.tags m6 gw.gzBid 0 gzStateSchema true
        ((FieldVals.empty.set "junk" (.int .i32 (BitVec.ofInt 32 0))).set "how" (.int .i32 (BitVec.ofInt 32 0))) := hs6
    have E6 : OSLocalEffect m2 m6 os2 os2 [(gw.gzBid, 0, 4), (gw.gzBid, 8, 16), (gw.gzBid, 68, 72), (gw.gzBid, 72, 76)]
        (fun _ => False) (fun _ => False) (fun _ => False) :=
      gzd_tail_eff (gzd_tail_eff (gzd_tail_eff (gzd_tail_eff (gzd_tail_eff0 m2 os2 _) hmut3' (by rw [hgzb]; rfl)
        (by simp)) hmut4' (by rw [hb3]; rfl) (by simp)) hmut5' (by rw [hb4]; rfl) (by simp)) hmut6'
        (by rw [hb5]; rfl) (by simp)
    have honly6 : ∀ r ∈ [(gw.gzBid, 0, 4), (gw.gzBid, 8, 16), (gw.gzBid, 68, 72), (gw.gzBid, 72, 76)],
        r.1 = gw.gzBid := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
    have hZS6 : ∀ fld, readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
      (gzd_mut_zs h hmut6' hb5 hne (by decide) fld).trans ((gzd_mut_zs h hmut5' hb4 hne (by decide) fld).trans (hZS4 fld))
    have hGS6 : ∀ fld, fld ≠ "strm" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "x" →
        readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld :=
      fun fld _ hj hh hx => (gzd_mut_gs_exc h hmut6' hb5 hne "how" (by decide) hh).trans
        ((gzd_mut_gs_exc h hmut5' hb4 hne "junk" (by decide) hj).trans (hGS4 hx))
    have hGF6 : ∀ fld, fld ∈ ["have", "next", "pos"] → readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" fld =
        readField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact (gzd_mut_gf h hmut6' hb5 hne (by decide)).trans (gzd_mut_gf h hmut5' hb4 hne (by decide))
      · exact (gzd_mut_gf h hmut6' hb5 hne (by decide)).trans (gzd_mut_gf h hmut5' hb4 hne (by decide))
      · exact (gzd_mut_gf h hmut6' hb5 hne (by decide)).trans (gzd_mut_gf h hmut5' hb4 hne (by decide))
    have hj6 := gzd_readInt_of_structAt hs6' (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)
      (by rw [FieldVals.set_ne _ _ (by decide)]; exact FieldVals.set_self _ _ _)
    have hh6 := gzd_readInt_of_structAt hs6' (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
      (FieldVals.set_self _ _ _)
    have z0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
    rw [z0] at hj6 hh6
    exact gzd_post_of h hE hX0 E6 honly6
      (fun b hb => (hmut6'.2.1 b hb).trans ((hmut5'.2.1 b hb).trans (hblk4 b hb)))
      (fun blk hb => by
        rw [hgzb] at hb; cases hb
        exact ⟨b6, hb6, gzd_meta_trans (gzd_meta_trans (gzd_meta_trans hm3 hm4) hm5) hm6⟩)
      hZS6 hGS6 ⟨0, hj6, by decide, by decide⟩ ⟨0, hh6, Or.inl rfl⟩
      (by rw [gzd_readNat_congr (hGF6 "have" (by simp))]; exact hhave4)
      (by rw [hGF6 "next" (by simp)]; exact hnext4)
      ((hGF6 "pos" (by simp)).trans hpos4) (Or.inl (by decide))
      (fun _ hk => Or.inr ⟨hh6, gzd_budCl_congr (hZS6 "avail_in") (hP1 hr1 hk)⟩)
  · exact gzd_post_of h hE hX0 E4 honly4 hblk4 hgzm4 hZS4 (fun _ _ _ _ hx => hGS4 hx) hjunk4 hhow4 hhave4 hnext4
      hpos4 (Or.inr (by decide)) (fun h0 => absurd h0 (by decide))
  · have r0 : r = 0 := BitVec.eq_of_toInt_eq (by rw [hr0]; rfl)
    subst r0
    refine gzd_post_of h hE hX0 E4 honly4 hblk4 hgzm4 hZS4 (fun _ _ _ _ hx => hGS4 hx) hjunk4 hhow4 hhave4 hnext4
      hpos4 (Or.inl rfl) (fun _ hk => ?_)
    rcases hP0 hr0 hk with c | ⟨c1, c2⟩
    · exact Or.inl (gzd_eofCl_congr (hGS4 (by decide)) (hZS4 "avail_in") c)
    · exact Or.inr ⟨by rw [gzd_readInt_congr (hGS4 (by decide))]; exact c1, gzd_budCl_congr (hZS4 "avail_in") c2⟩

end Zlib.Proof.GzreadDc
