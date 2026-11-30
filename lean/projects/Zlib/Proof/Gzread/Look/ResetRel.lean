import Zlib.Proof.Gzread.Look.ResetAt
import Zlib.Proof.Gzread.Look.InitFailMem

/-! # `gz_look`: the reset-tail memory relation from the frozen `inflateReset` post and the three
stores (`Zlib.Proof.GzreadLookResetRel`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_por_mut {m m' : Mem} {b : BlockId} {poff : Int64} {len : Nat}
    (hpr : PreservesOutsideRange m m' b poff len) (hpo : 0 ≤ poff.toInt) :
    ∃ mA : Mem, MemMutRange m mA b poff.toInt.toNat (poff.toInt.toNat + len) ∧ mA.blocks b = m'.blocks b := by
  let mA : Mem :=
    { blocks := fun x => if x = b then m'.blocks b else m.blocks x
      nextBlock := max m.nextBlock m'.nextBlock
      fresh := fun x hx => by
        by_cases hxb : x = b
        · subst hxb; simp only [ite_true]; exact m'.fresh x (Nat.le_trans (Nat.le_max_right _ _) hx)
        · simp only [hxb, ite_false]; exact m.fresh x (Nat.le_trans (Nat.le_max_left _ _) hx) }
  refine ⟨mA, ⟨Nat.le_max_left _ _, fun x hx => by simp [mA, hx], fun blk hb => ?_⟩, by simp [mA]⟩
  obtain ⟨blk', hb', hby⟩ := hpr.2 blk hb
  obtain ⟨blk2, hb2, h1, h2, h3, h4, h5⟩ := hpr.1 blk hb
  rw [hb'] at hb2; cases hb2
  exact ⟨blk', by simp [mA, hb'], ⟨h1, h2, h3, h4, h5⟩, fun i hi => hby i (by omega)⟩

theorem gzr_rf_mut {tags : TypeEnv} {m m' : Mem} {os : OSState} {b : BlockId} {blk : Block} {lo hi : Nat}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete tags schema) (hok : StructLayoutOK tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hdisj : ∀ fd ∈ schema.fields, fd.name = fld → hi ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ lo) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  have E : OSLocalEffect m m' os os [(b, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  exact gzAv_readField_pres E hb hne id (fun _ => rfl) hty hcomp hok hoff hsmall hdisj

theorem gzr_gzState_disj {lo hi : Nat} (fl : List String)
    (hall : gzStateSchema.fields.all (fun f => fl.contains f.name || decide (hi ≤ f.off ∨ f.off + f.sz ≤ lo)) = true)
    {fld : String} (hfld : fl.contains fld = false) :
    ∀ fd ∈ gzStateSchema.fields, fd.name = fld → hi ≤ 0 + fd.off ∨ 0 + fd.off + fd.sz ≤ lo := by
  intro fd hmem hname
  have := List.all_eq_true.mp hall fd hmem
  rw [hname, hfld, Bool.false_or] at this
  have := of_decide_eq_true this; omega

theorem gzr_junk_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ j, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "junk" = some j := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, _⟩
  rw [hmd] at r1; cases r1
  obtain ⟨j, _, _, _, hj, _⟩ := H rfl
  exact ⟨j, hj⟩

theorem gzr_resetRel_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat} {rv : Val} {m1 : Mem} {os1 : OSState} {m4 : Mem}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hpo : FrozenInflateResetPost prog gEnv m0 os0 m os [.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))]
      rv m1 os1)
    (hmut : MemMutRange m1 m4 gw.gzBid 64 76)
    (HS : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 ∧
      readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
      (∃ j, readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1)) :
    ∃ iw iw', GzrResetRel prog.tags gEnv m os gw iw iw' m4 os1 := by
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  rw [h136] at hpo
  have hnd := hstep.2.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hstep.2.1.2.1
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  rcases hstep.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszF] at f3; cases f3
  rw [hstep.2.2.1] at f1; cases f1
  obtain ⟨_, _, _, iw, _, _, _, _, hst, _, _, _, _, _, _, _, _, _, _, _, _, hisi, hacc0, _⟩ := hread ⟨hpos, rfl⟩
  obtain ⟨⟨_, hos1, _, sP, sb, soff, iw0, iw', hargs, hsp, hisi0, hstid, hwin, hisi1, _, _, _, haccF, h4, hmd, hbt,
    _, _, _, _, hhead, hmsgN, hpor, _, _, _⟩, sb2, soff2, iw2, iw2', freed, hargs2, hisi2, hstid2, hwin2, hfreed, LE⟩ := hpo
  simp only [List.cons.injEq, and_true] at hargs hargs2
  subst hargs; cases hsp
  cases hargs2
  subst os1
  have e0 := InflateStateInv.gzr_witness_unique hisi0 hisi
  have e2 := InflateStateInv.gzr_witness_unique hisi2 hisi
  subst iw0; subst iw2
  -- the gz block at m1 and the two steps
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  obtain ⟨g1, hg1, _⟩ := hpor.1 gzb hgzb
  obtain ⟨mA, hmA, hmAb⟩ := gzr_por_mut hpor (by decide)
  rw [hdec] at hmA
  have E1 := LE.to_osLocalEffect
  rw [hdec] at E1
  have E2 : OSLocalEffect m1 m4 os os [(gw.gzBid, 64, 76)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m1 os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hg1]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have C := (E1.trans E2).mono (mr2 := [(gw.gzBid, 64, 76), (gw.gzBid, 136, 248)]) (mb2 := fun b => b ∈ iw.ownedList)
    (a2 := fun _ => False)
    (fun b i ⟨r, hr, hrb, h1, h2⟩ => ⟨r, by simp only [List.mem_append, List.mem_singleton] at hr; rcases hr with rfl | rfl <;> simp, hrb, h1, h2⟩)
    (fun b ⟨r, hr, hrb⟩ => ⟨r, by simp only [List.mem_append, List.mem_singleton] at hr; rcases hr with rfl | rfl <;> simp, hrb⟩)
    (fun b hb => by
      rcases hb with hb | hb | ⟨_, hb⟩
      · rw [hb]; simp [InflateWitness.ownedList]
      · exact hb.elim
      · exact hb.elim)
    (fun b hb => by rcases hb with ⟨hb, _⟩ | hb <;> exact hb.elim)
  -- window facts
  have hwin_m1 : ∀ wb, iw'.win? = some wb → ∃ wblk, m1.blocks wb = some wblk := by
    intro wb hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w1⟩, _⟩ := hisi1
    rw [hw] at w1
    obtain ⟨_, _, _, wblk, hwb, _⟩ := w1
    exact ⟨wblk, hwb⟩
  have hwin_ne : ∀ wb, iw.win? = some wb → wb ≠ iw.stBid := hisi.2.1
  have hiw_owned : ∀ b, b ∈ iw.ownedList → b ∈ gw.ownedList := fun b hb => by
    rw [gzr_ownedList_split, hst]; exact List.mem_append_right _ hb
  have C' := gzAv_osEff_congr (a2 := fun _ => False)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList)
    (fun _ => Iff.rfl) (fun b => ⟨fun hf => ?f1, fun hf => ?f2⟩) C
  case f1 =>
    rcases hf with hf | ⟨hf, _⟩
    · obtain ⟨hwb, _⟩ := hfreed b hf
      refine ⟨hiw_owned b (by simp [InflateWitness.ownedList, hwb]), fun hb' => ?_⟩
      rw [gzr_ownedList_split] at hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact gzr_notin_stream hnd hst hb' (by simp [InflateWitness.ownedList, hwb])
      · simp only [GzWitness.streamOwnedList, InflateWitness.ownedList, List.mem_cons] at hb'
        rcases hb' with hb' | hb'
        · exact hwin_ne b hwb (hb'.trans hstid)
        · cases hw' : iw'.win? with
          | none => rw [hw'] at hb'; cases hb'
          | some wb =>
            rw [hw'] at hb'; simp at hb'; subst hb'
            obtain ⟨_, hm1⟩ := hwin_m1 _ hw'
            obtain ⟨_, _, _, hnone⟩ := LE.2.2.2.2.1 _ hf
            rw [hnone] at hm1; cases hm1
    · exact hf.elim
  case f2 =>
    obtain ⟨hb, hnb⟩ := hf
    have hbi := gzr_owned_reset_diff hst hb hnb
    left
    have hnst : b ≠ iw.stBid := fun he => hnb (by
      rw [gzr_ownedList_split]; refine List.mem_append_right _ ?_
      simp [GzWitness.streamOwnedList, InflateWitness.ownedList, he, hstid])
    have hwb : iw.win? = some b := by
      simp only [InflateWitness.ownedList, List.mem_cons] at hbi
      rcases hbi with hbi | hbi
      · exact absurd hbi hnst
      · cases hw : iw.win? with
        | none => rw [hw] at hbi; cases hbi
        | some wb => rw [hw] at hbi; simp at hbi; rw [hbi]
    rcases hwin with hwq | ⟨hwn, hfr⟩
    · exfalso; apply hnb
      rw [gzr_ownedList_split]; refine List.mem_append_right _ ?_
      simp [GzWitness.streamOwnedList, InflateWitness.ownedList, hwq, hwb]
    · obtain ⟨blk, hblk, _⟩ := hstep.2.1.owned_heap b hb
      rcases LE.to_osLocalEffect.2.2.2.2.2.2.2.2.1 b blk hblk (hfr b hwb) with hf | ⟨_, hs⟩
      · exact hf
      · exact absurd rfl hs
  have hI := hstep.1.1
  have hok_g := gzStateLayoutOK_of_init hI
  have hcp_g := gzStateSchemaComplete_of_init hI
  have hok_z := zStreamLayoutOK_of_init hI
  have hcp_z := zStreamSchemaComplete_of_init hI
  have hgzF : gw.gzBid ∈ gw.gzBid :: gw.pathBid :: gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList := by simp
  have hiw'sub : ∀ b, b ∈ iw'.ownedList → b ∈ iw.ownedList := fun b hb => by
    simp only [InflateWitness.ownedList, List.mem_cons] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (hb.trans hstid)
    · right; rcases hwin with hw | ⟨hw, _⟩
      · rw [← hw]; exact hb
      · rw [hw] at hb; cases hb
  -- m1 → m4: reads of the z_stream at `gz+136`
  have zs4 : ∀ fld, readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
    gzr_rf_mut hmut hg1 hne_err rfl hcp_z hok_z (base := 136) (by decide) (by decide)
      (fun fd _ _ => Or.inl (by omega))
  have zsN4 : ∀ fld, readNatField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld => by
    unfold readNatField?; rw [zs4]
  have zsI4 : ∀ fld, readIntField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld => by
    unfold readIntField?; rw [zs4]
  have hst4 : m4.blocks iw'.stBid = m1.blocks iw'.stBid :=
    hmut.2.1 _ (fun he => gzr_notin_stream hnd hst hgzF (he ▸ hiw'sub _ (by simp [InflateWitness.ownedList])))
  have a1 : ∀ fld, fld ≠ "direct" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "strm" →
      readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2 h3 h4
    rw [gzr_rf_mut hmut hg1 hne_err rfl hcp_g hok_g (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_),
      readField?_congr_block prog.tags hmAb.symm,
      gzr_rf_mut hmA hgzb hne_err rfl hcp_g hok_g (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_)]
    · have hall : gzStateSchema.fields.all (fun f => f.name == "strm" ||
          decide (248 ≤ f.off ∨ f.off + f.sz ≤ 136)) = true := by decide
      have := List.all_eq_true.mp hall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) h4
      · omega
    · have hall : gzStateSchema.fields.all (fun f => f.name == "how" || f.name == "junk" || f.name == "direct" ||
          decide (76 ≤ f.off ∨ f.off + f.sz ≤ 64)) = true := by decide
      have := List.all_eq_true.mp hall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ((e | e) | e) | e
      · exact absurd (hname.symm.trans e) h3
      · exact absurd (hname.symm.trans e) h2
      · exact absurd (hname.symm.trans e) h1
      · omega
  have a2 : ∀ fld, readField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := by
    intro fld
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 64)) = true := by decide
    rw [gzr_rf_mut hmut hg1 hne_err rfl (hI.base.prog_tags_eq ▸ gzFileSchemaComplete) (hI.base.prog_tags_eq ▸ gzFileLayoutOK)
        (base := 0) (by decide) (by decide) (fun fd hmem _ => Or.inr (by
          have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem); omega)),
      readField?_congr_block prog.tags hmAb.symm,
      gzr_rf_mut hmA hgzb hne_err rfl (hI.base.prog_tags_eq ▸ gzFileSchemaComplete) (hI.base.prog_tags_eq ▸ gzFileLayoutOK)
        (base := 0) (by decide) (by decide) (fun fd hmem _ => Or.inr (by
          have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem); omega))]
  have a3 := (zs4 "next_in").trans (h4 "next_in" (by simp))
  have a4 := (zs4 "avail_in").trans (h4 "avail_in" (by simp))
  obtain ⟨a5, a6, a7⟩ := HS
  have a8 : InflateStateInv prog.tags gEnv m4 (.ptr gw.gzBid 136) iw' := by
    refine InflateStateInv.congr_blocks rfl (fun b hb => hmut.2.1 _ (fun he => gzr_notin_stream hnd hst hgzF
      (he ▸ hiw'sub b hb))) ⟨zs4 _, zs4 _, zs4 _, zs4 _⟩ (fun b blk hb hk _ => ?_) hisi1
    by_cases hbg : b = gw.gzBid
    · subst hbg
      obtain ⟨_, hgb, _, _, _, hgk', _⟩ := hpor.1 gzb hgzb
      rw [hgb] at hb; cases hb; rw [hgk', hgzk] at hk; cases hk
    · exact hmut.2.1 _ hbg
  have a9 : StreamAccumulatorsInit prog.tags m4 (.ptr gw.gzBid 136) := by
    obtain ⟨⟨t1, e1⟩, ⟨t2, e2⟩, ⟨t3, e3⟩, ⟨t4, e4⟩⟩ := haccF hacc0
    exact ⟨⟨t1, (zsN4 _).trans e1⟩, ⟨t2, (zsN4 _).trans e2⟩, ⟨t3, (zsN4 _).trans e3⟩, ⟨t4, (zsI4 _).trans e4⟩⟩
  have a10 := (readField?_congr_block prog.tags hst4).trans hhead
  have a11 := (zs4 "msg").trans hmsgN
  have a12 := (readNatField?_congr_block prog.tags hst4).trans hmd
  have a13 := (readNatField?_congr_block prog.tags hst4).trans hbt
  refine ⟨iw, iw', rfl, hst, hstid, ?_, C', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases hwin with h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

end Zlib.Proof.Gzread
