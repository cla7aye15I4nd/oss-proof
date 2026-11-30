import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc13
import Zlib.Proof.Gzread.Look.AvailThen
import Zlib.Proof.Gzread.Look.ResetRel

/-! # `gzungetc`: the state after the push-back stores (`Zlib.Proof.GzreadPubUngetc14`)

From a reached state `m1` (`GzrpUSt`) and the memory chain of the stores
(`x.have`/`x.next` in `[0,16)`; the byte at `out + o`; `x.pos` in `[16,24)`; `past` in `[92,96)`),
the reached state at the end (`GzrpUSt` again, so any `return` meets the body post). -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- A reached state followed by a local effect on the handle's owned blocks is a reached state. -/
theorem gzrp_ungetc_St_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {mE : Mem}
    {mr : List (BlockId × Nat × Nat)} (hgw : GzStateInv prog.tags gEnv m gw)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (heff : OSLocalEffect m1 mE os1 os1 mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 ∈ gw1.ownedList)
    (hinv : GzStateInv prog.tags gEnv mE gw1)
    (hmode : readIntField? prog.tags mE (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247)
    (hsafe : GzStrmMsgSafe prog.tags mE os1 gw1.gzBid) :
    GzrpUSt prog gEnv m0 os0 m os gw mE os1 gw1 := by
  obtain ⟨S1, F1, _, hg, hb1, hb2⟩ := St
  have F2 := frozenGzReadStepPost_of_ownedOnly S1 heff honly
    (GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hinv) hmode hsafe
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have F := frozenGzReadStepPost_trans hown F1 F2
  exact ⟨gzr_stepPre_of_post F.1, F, hinv, hg, hb1, hb2⟩

theorem gzrp_out_blk {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    {ob : BlockId} (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) (hout : gw.out? = some ob) :
    ∃ blk, m.blocks ob = some blk ∧ 2 * sz ≤ blk.size := by
  rcases h with ⟨_, _, _, _, hrest⟩
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level, strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  obtain ⟨_, inBid, outBid, _, _, outBlk, _, hout', _, _, _, _, _, _, _, hob, _, _, hosz, _⟩ := hread ⟨hpos, rfl⟩
  rw [hout] at hout'; cases hout'
  exact ⟨outBlk, hob, hosz⟩

theorem gzrp_ungetc_final_St {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw) (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    {sz h' o : Nat} {ob : BlockId} {P : Int} {m2 m3 m4 m5 : Mem} {u : BitVec 8}
    (hszF : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hsz0 : 0 < sz)
    (hout : gw1.out? = some ob)
    (hhave1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some (h' - 1)) (hh1 : 1 ≤ h')
    (hpos1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some P)
    (hbytes : ∀ blk, m1.blocks ob = some blk → ∀ j, j + 1 < h' → ∃ u' : UInt8, blk.bytes (o + 1 + j) = .byte u')
    (hr : o + h' ≤ 2 * sz)
    (hm12 : MemMutRange m1 m2 gw1.gzBid 0 16)
    (hw23 : Sem.writeVal m2 ob (Int64.ofNat o) (.int .u8) (.int .u8 u) = some m3)
    (hm34 : MemMutRange m3 m4 gw1.gzBid 16 24)
    (hm45 : MemMutRange m4 m5 gw1.gzBid 92 96)
    (hpast : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "past" = some 0)
    (hnext : readField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat o)))
    (hhave : readNatField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some h')
    (hposF : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some (P - 1)) :
    GzrpUSt prog gEnv m0 os0 m os gw m5 os1 gw1 ∧
      readField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "skip" =
        readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" := by
  have S1 := St.1
  have hinv1 := St.2.2.1
  have hnd := hinv1.1
  have hmode1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := S1.2.2.1
  have hgzmem : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  have hne : gw1.gzBid ≠ os1.errnoBlk := by rw [S1.1.2.2.errnoBlkEq]; exact (S1.2.2.2.1 _ hgzmem).2
  have hgo : gw1.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hog : ob ≠ gw1.gzBid := fun e => hgo e.symm
  obtain ⟨gzb, hgzb, _⟩ := hinv1.owned_heap _ hgzmem
  obtain ⟨obk, hobk, _, hobp⟩ := hinv1.owned_heap _ hobmem
  -- blocks along the chain
  have hb2 : ∀ x, x ≠ gw1.gzBid → m2.blocks x = m1.blocks x := hm12.2.1
  have hob2 : m2.blocks ob = some obk := (hb2 ob hog).trans hobk
  have hwb := writeVal_int_writeBytes hob2 hw23
  have hb3 : ∀ x, x ≠ ob → m3.blocks x = m2.blocks x := fun x hx => writeBytes_blocks_ne hwb hx
  have hob3 := writeBytes_blocks_eq hob2 hwb
  have hb4 : ∀ x, x ≠ gw1.gzBid → m4.blocks x = m3.blocks x := hm34.2.1
  have hb5 : ∀ x, x ≠ gw1.gzBid → m5.blocks x = m4.blocks x := hm45.2.1
  obtain ⟨g2, hg2, hme2, _⟩ := hm12.2.2 gzb hgzb
  have hg3 : m3.blocks gw1.gzBid = some g2 := (hb3 _ hgo).trans hg2
  obtain ⟨g4, hg4, hme4, _⟩ := hm34.2.2 g2 hg3
  obtain ⟨g5, hg5, hme5, _⟩ := hm45.2.2 g4 hg4
  have hkeep : ∀ b, b ≠ gw1.gzBid → b ≠ ob → m5.blocks b = m1.blocks b := fun b h1 h2 =>
    (hb5 b h1).trans ((hb4 b h1).trans ((hb3 b h2).trans (hb2 b h1)))
  have hgzm : ∀ blk, m1.blocks gw1.gzBid = some blk → ∃ blk', m5.blocks gw1.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by
      rw [hgzb] at hb; cases hb
      exact ⟨g5, hg5, hme2.trans (hme4.trans hme5)⟩
  obtain ⟨obk', hobk', hosz⟩ := gzrp_out_blk hinv1 hszF hsz0 hmode1 hout
  rw [hobk] at hobk'; cases hobk'
  have hxo : (Int64.ofNat o).toInt.toNat = o := by
    have hlt : o < 2 ^ 63 := by have := gzrp_blk_size_lt obk; omega
    rw [gzrp_i64_ofNat_toInt hlt]; rfl
  have hlen : (Mem.encodeInt .u8 u).length = 1 := by simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]
  have hobm : ∀ blk, m1.blocks ob = some blk → ∃ blk', m5.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < h', ∃ u' : UInt8, blk'.bytes (o + j) = .byte u' := fun blk hb => by
    rw [hobk] at hb; cases hb
    refine ⟨_, (hb5 ob hog).trans ((hb4 ob hog).trans hob3), ⟨rfl, rfl, rfl, rfl, rfl⟩, fun j hj => ?_⟩
    dsimp only
    rw [hxo, hlen]
    by_cases hj0 : j = 0
    · subst hj0; simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]
    · split
      · omega
      obtain ⟨u', hu'⟩ := hbytes obk hobk (j - 1) (by omega)
      exact ⟨u', by rw [show o + j = o + 1 + (j - 1) by omega]; exact hu'⟩
  have hGS : ∀ fld, fld ≠ "x" → fld ≠ "past" →
      readField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld := by
    intro fld h1 h2
    have hfl : ["x", "past"].contains fld = false := by simp [h1, h2]
    have e5 := gzr_rf_mut hm45 hg4 hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
      (off := 0) (base := 0) (by decide) (by decide) (gzr_gzState_disj ["x", "past"] (by decide) hfl)
    have e4 := gzr_rf_mut hm34 hg3 hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
      (off := 0) (base := 0) (by decide) (by decide) (gzr_gzState_disj ["x", "past"] (by decide) hfl)
    have e3 : readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gw1.gzBid 0) "gz_state" fld :=
      readField?_congr_block prog.tags (hb3 _ hgo)
    have e2 := gzr_rf_mut hm12 hgzb hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
      (off := 0) (base := 0) (by decide) (by decide) (gzr_gzState_disj ["x", "past"] (by decide) hfl)
    exact e5.trans (e4.trans (e3.trans e2))
  have hZS : ∀ fld, readField? prog.tags m5 (.ptr gw1.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" fld := by
    intro fld
    have e5 := gzr_rf_mut hm45 hg4 hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h)
      (off := 136) (base := 136) (by decide) (by decide) (fld := fld) (fun fd _ _ => Or.inl (by omega))
    have e4 := gzr_rf_mut hm34 hg3 hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h)
      (off := 136) (base := 136) (by decide) (by decide) (fld := fld) (fun fd _ _ => Or.inl (by omega))
    have e3 : readField? prog.tags m3 (.ptr gw1.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m2 (.ptr gw1.gzBid 136) "z_stream_s" fld :=
      readField?_congr_block prog.tags (hb3 _ hgo)
    have e2 := gzr_rf_mut hm12 hgzb hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h)
      (off := 136) (base := 136) (by decide) (by decide) (fld := fld) (fun fd _ _ => Or.inl (by omega))
    exact e5.trans (e4.trans (e3.trans e2))
  have hinv5 := gzrp_inv_after_unget hinv1 hszF hsz0 hmode1 hout hkeep hgzm hobm hGS hpast hnext hhave hposF
    (fun x hv hx hh => by
      rw [hpos1] at hx; cases hx; rw [hhave1] at hh; cases hh; omega) hZS hr
  have hm23 := memMutRange_of_writeVal_int hob2 hw23
  rw [hxo] at hm23
  have E1 := (OSLocalEffect.refl_mr m1 os1 [(gw1.gzBid, 0, 24), (gw1.gzBid, 92, 96), (ob, o, o + 1)]).step_range_mem
    hm12 (lo := 0) (hi := 24) (by rw [hgzb]; rfl) (by simp) (Nat.le_refl _) (by omega)
  have E2 := E1.step_range_mem hm23 (lo := o) (hi := o + 1) (by rw [hob2]; rfl) (by simp) (Nat.le_refl _) (by simp [IntKind.bytes, IntKind.bits])
  have E3 := E2.step_range_mem hm34 (lo := 0) (hi := 24) (by rw [hg3]; rfl) (by simp) (by omega) (Nat.le_refl _)
  have E4 := E3.step_range_mem hm45 (lo := 92) (hi := 96) (by rw [hg4]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have hmode5 : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hGS "mode" (by decide) (by decide)) hmode1
  have hsS : readNatField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" := gzr_natField_eq (hGS "size" (by decide) (by decide))
  refine ⟨gzrp_ungetc_St_after hgw St E4 (fun r hr => ?_) hinv5 hmode5
    (fun s hs hp hmd old ho mb hmb => S1.2.2.2.2.2 s (by rw [← hsS]; exact hs) hp hmode1 old ho mb
      (by rw [← hZS "msg"]; exact hmb)), hGS "skip" (by decide) (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hgzmem
  · exact hgzmem
  · exact hobmem

end Zlib.Proof.GzreadPub
