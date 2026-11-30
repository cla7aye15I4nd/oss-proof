import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc20

/-! # `gzungetc`: the state after the move to the end (`Zlib.Proof.GzreadPubUngetc21`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_gzFile_disj816 {fld : String} (h : fld = "have" ∨ fld = "pos") :
    ∀ fd ∈ gzFileSchema.fields, fd.name = fld → 16 ≤ 0 + fd.off ∨ 0 + fd.off + fd.sz ≤ 8 := by
  intro fd hm hn
  simp only [gzFileSchema, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rcases h with rfl | rfl <;> simp_all

theorem gzrp_copy_final_St {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw) (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    {sz xh : Nat} {ob : BlockId} {m2 m3 : Mem}
    (hszF : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hsz0 : 0 < sz)
    (hout : gw1.out? = some ob)
    (hhv : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh) (hxh2 : xh ≤ 2 * sz)
    (hm12 : MemMutRange m1 m2 ob (2 * sz - xh) (2 * sz))
    (hby2 : ∀ blk, m2.blocks ob = some blk → ∀ j, 2 * sz - xh ≤ j → j < 2 * sz → ∃ u : UInt8, blk.bytes j = .byte u)
    (hm23 : MemMutRange m2 m3 gw1.gzBid 8 16)
    (hnx3 : readField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (2 * sz - xh)))) :
    GzrpUSt prog gEnv m0 os0 m os gw m3 os1 gw1 ∧
      readNatField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz ∧
      readNatField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧
      readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "skip" =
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
  obtain ⟨obk, hobk, _⟩ := hinv1.owned_heap _ hobmem
  have hg2 : m2.blocks gw1.gzBid = some gzb := (hm12.2.1 _ hgo).trans hgzb
  obtain ⟨g3, hg3, hme3, _⟩ := hm23.2.2 gzb hg2
  obtain ⟨o2, ho2, hmo2, hbo2⟩ := hm12.2.2 obk hobk
  have hkeep : ∀ b, b ≠ gw1.gzBid → b ≠ ob → m3.blocks b = m1.blocks b := fun b h1 h2 =>
    (hm23.2.1 b h1).trans (hm12.2.1 b h2)
  have hgzm : ∀ blk, m1.blocks gw1.gzBid = some blk → ∃ blk', m3.blocks gw1.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨g3, hg3, hme3⟩
  have hob3 : m3.blocks ob = some o2 := (hm23.2.1 ob hog).trans ho2
  have hobm : ∀ blk, m1.blocks ob = some blk → ∃ blk', m3.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < xh, ∃ u : UInt8, blk'.bytes (2 * sz - xh + j) = .byte u := fun blk hb => by
    rw [hobk] at hb; cases hb
    exact ⟨o2, hob3, hmo2, fun j hj => hby2 o2 ho2 _ (by omega) (by omega)⟩
  have hGS3 : ∀ fld, readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld =
      readField? prog.tags m2 (.ptr gw1.gzBid 0) "gz_state" fld → readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld := fun fld e =>
    e.trans (readField?_congr_block prog.tags ((hm12.2.1 _ hgo)))
  have hGS : ∀ fld, fld ≠ "x" → fld ≠ "past" →
      readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld := by
    intro fld h1 h2
    have hfl : ["x", "past"].contains fld = false := by simp [h1, h2]
    exact hGS3 fld (gzr_rf_mut hm23 hg2 hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
      (off := 0) (base := 0) (by decide) (by decide) (gzr_gzState_disj ["x", "past"] (by decide) hfl))
  have hpastE : readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "past" =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "past" :=
    hGS3 "past" (gzr_rf_mut hm23 hg2 hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
      (off := 0) (base := 0) (by decide) (by decide) (gzr_gzState_disj ["x"] (by decide) (by decide)))
  have hFC : StructSchemaComplete prog.tags gzFileSchema := h.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFile : ∀ fld, (fld = "have" ∨ fld = "pos") → readField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" fld := fun fld hf =>
    (gzr_rf_mut hm23 hg2 hne rfl hFC (gzFileLayoutOK_of_init h) (off := 0) (base := 0)
      (by decide) (by decide) (gzrp_gzFile_disj816 hf)).trans (readField?_congr_block prog.tags ((hm12.2.1 _ hgo)))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, past0, _, _, _, _, _, xP, _, _, _, _, _, _, f7, _, _, _, _, _, f13, _⟩ :=
    hinv1
  have hpast : readIntField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "past" = some past0 :=
    readIntField?_of_field_eq hpastE f7
  have hhave3 : readNatField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh :=
    readNatField?_of_field_eq (hFile "have" (Or.inl rfl)) hhv
  have hpos3 : readIntField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xP :=
    readIntField?_of_field_eq (hFile "pos" (Or.inr rfl)) f13
  have hZS : ∀ fld, readField? prog.tags m3 (.ptr gw1.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" fld := fun fld =>
    (gzr_rf_mut hm23 hg2 hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h)
      (off := 136) (base := 136) (by decide) (by decide) (fld := fld) (fun fd _ _ => Or.inl (by omega))).trans
      (readField?_congr_block prog.tags ((hm12.2.1 _ hgo)))
  have hinv3 := gzrp_inv_after_unget St.2.2.1 hszF hsz0 hmode1 hout hkeep hgzm hobm hGS hpast hnx3 hhave3 hpos3
    (fun x hv hx hh => by
      rw [f13] at hx; cases hx; rw [hhv] at hh; cases hh; exact ⟨Int.le_refl _, rfl⟩) hZS (by omega)
  have E1 := (OSLocalEffect.refl_mr m1 os1 [(ob, 0, 2 * sz), (gw1.gzBid, 8, 16)]).step_range_mem
    hm12 (lo := 0) (hi := 2 * sz) (by rw [hobk]; rfl) (by simp) (by omega) (Nat.le_refl _)
  have E2 := E1.step_range_mem hm23 (lo := 8) (hi := 16) (by rw [hg2]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have hmode3 : readIntField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hGS "mode" (by decide) (by decide)) hmode1
  have hsS : readNatField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" := gzr_natField_eq (hGS "size" (by decide) (by decide))
  refine ⟨gzrp_ungetc_St_after hgw St E2 (fun r hr => ?_) hinv3 hmode3
    (fun s hs hp hmd old ho mb hmb => S1.2.2.2.2.2 s (by rw [← hsS]; exact hs) hp hmode1 old ho mb
      (by rw [← hZS "msg"]; exact hmb)), by rw [hsS]; exact hszF, hhave3, hGS "skip" (by decide) (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hobmem
  · exact hgzmem

end Zlib.Proof.GzreadPub
