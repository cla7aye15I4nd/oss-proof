import Zlib.Proof.Gzread.Look.CopyMut

/-! # `gz_look` raw copy without overflow: the pre-tied post from the step chain
`x.next = out; memcpy; have = gz_room(…); avail_in = 0; how = COPY` (`Zlib.Proof.GzreadLookCopyChain`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Reads of a field of `gz` across the copy chain, when the field avoids `[0,16)`, `[72,76)`, `[144,148)`. -/
theorem gzr_copy_rf {tags : TypeEnv} {m m1 m2 m3 m4 m5 m6 : Mem} {os : OSState} {gz ob : BlockId} {a : Nat}
    {blk : Block} (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) (hgo : gz ≠ ob)
    (hm1 : MemMutRange m m1 gz 8 16) (hm2 : MemMutRange m1 m2 ob 0 a) (hm3 : MemBlocksUnchanged m2 m3)
    (hm4 : MemMutRange m3 m4 gz 0 4) (hm5 : MemMutRange m4 m5 gz 144 148) (hm6 : MemMutRange m5 m6 gz 72 76)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete tags schema) (hok : StructLayoutOK tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hd1 : ∀ fd ∈ schema.fields, fd.name = fld → 16 ≤ base + fd.off)
    (hd5 : ∀ fd ∈ schema.fields, fd.name = fld → 148 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 144)
    (hd6 : ∀ fd ∈ schema.fields, fd.name = fld → 76 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 72) :
    readField? tags m6 (.ptr gz off) st fld = readField? tags m (.ptr gz off) st fld := by
  obtain ⟨b1, hb1, _⟩ := hm1.2.2 blk hb
  have e2 : m2.blocks gz = m1.blocks gz := hm2.2.1 gz hgo
  have e3 : m3.blocks gz = m2.blocks gz := hm3.2 gz
  have hb3 : m3.blocks gz = some b1 := e3.trans (e2.trans hb1)
  obtain ⟨b4, hb4, _⟩ := hm4.2.2 b1 hb3
  obtain ⟨b5, hb5, _⟩ := hm5.2.2 b4 hb4
  rw [gzr_rf_mut hm6 hb5 hne hty hcomp hok hoff hsmall hd6, gzr_rf_mut hm5 hb4 hne hty hcomp hok hoff hsmall hd5,
    gzr_rf_mut hm4 hb3 hne hty hcomp hok hoff hsmall (fun fd h1 h2 => Or.inl (by have := hd1 fd h1 h2; omega)),
    readField?_congr_block tags e3, readField?_congr_block tags e2,
    gzr_rf_mut hm1 hb hne hty hcomp hok hoff hsmall (fun fd h1 h2 => Or.inl (hd1 fd h1 h2))]

theorem gzr_err_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ e, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧ ((gw.msg?.isSome = true → e ≠ -4) ∧ -5 ≤ e ∧ e ≤ 0) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
    _, _, _, _, _, _, _, _, _, _, f11, _, _, _, b2, _⟩
  exact ⟨err, f11, b2⟩

theorem gzr_gzState_disj_copy : gzStateSchema.fields.all (fun f => f.name == "x" || f.name == "how" ||
    f.name == "err" || f.name == "msg" || f.name == "strm" ||
    decide (16 ≤ f.off ∧ (148 ≤ f.off ∨ f.off + f.sz ≤ 144) ∧ (76 ≤ f.off ∨ f.off + f.sz ≤ 72))) = true := by decide

theorem gzr_gzStateNoErr_disj : gzStateSchema.fields.all (fun f => f.name == "x" || f.name == "how" ||
    f.name == "strm" ||
    decide (16 ≤ f.off ∧ (148 ≤ f.off ∨ f.off + f.sz ≤ 144) ∧ (76 ≤ f.off ∨ f.off + f.sz ≤ 72))) = true := by decide

theorem gzr_zStream_disj_copy : zStreamSchema.fields.all (fun f => f.name == "avail_in" ||
    decide (148 ≤ 136 + f.off ∨ 136 + f.off + f.sz ≤ 144)) = true := by decide

theorem gzr_lookAt_copy_noerr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 m3 m4 m5 m6 : Mem} {os : OSState} {gw : GzWitness} {ob : BlockId} {sz a r : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hm1 : MemMutRange m m1 gw.gzBid 8 16)
    (hnx1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hm2 : MemMutRange m1 m2 ob 0 a)
    (hob2 : ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u)
    (hm3 : MemBlocksUnchanged m2 m3) (hm4 : MemMutRange m3 m4 gw.gzBid 0 4)
    (hhv4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r)
    (hm5 : MemMutRange m4 m5 gw.gzBid 144 148)
    (hai5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hm6 : MemMutRange m5 m6 gw.gzBid 72 76)
    (hhow6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "how" = some 1)
    (hr : r ≤ sz)
    (hbound : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r : Int) ≤ 2 ^ 63 - 1) :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 0)) m6 os := by
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hout]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  obtain ⟨b1, hb1, _⟩ := hm1.2.2 gzb hgzb
  have hb2 : m2.blocks gw.gzBid = some b1 := (hm2.2.1 _ hgo).trans hb1
  have hb3 : m3.blocks gw.gzBid = some b1 := (hm3.2 _).trans hb2
  obtain ⟨b4, hb4, _⟩ := hm4.2.2 b1 hb3
  obtain ⟨b5, hb5, _⟩ := hm5.2.2 b4 hb4
  obtain ⟨obk, hobk, _⟩ := hstep.2.1.owned_heap ob hobmem
  have hob1 : m1.blocks ob = some obk := (hm1.2.1 _ (Ne.symm hgo)).trans hobk
  have hS : ∀ {x : Mem} {b : BlockId} {blk : Block}, x.blocks b = some blk → (x.blocks b).isSome = true :=
    fun h => by rw [h]; rfl
  have E6 := ((((((OSLocalEffect.refl_mr m os
      [(gw.gzBid, 0, 16), (ob, 0, a), (gw.gzBid, 144, 148), (gw.gzBid, 72, 76)]).step_range_mem (lo := 0) (hi := 16) hm1
      (hS hgzb) (by simp) (by omega) (by omega)).step_range_mem (lo := 0) (hi := a) hm2 (hS hob1) (by simp)
      (Nat.le_refl _) (Nat.le_refl _)).step_range_mem (lo := 0) (hi := 16)
      (gzr_mmr_of_unchanged hm3 gw.gzBid) (hS hb2) (by simp) (Nat.le_refl _) (by omega)).step_range_mem (lo := 0) (hi := 16)
      hm4 (hS hb3) (by simp) (Nat.le_refl _) (by omega)).step_range_mem (lo := 144) (hi := 148) hm5 (hS hb4) (by simp)
      (Nat.le_refl _) (Nat.le_refl _)).step_range_mem (lo := 72) (hi := 76)
      hm6 (hS hb5) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have E := gzAv_osEff_congr
    (a2 := fun b => b ∈ ({ gw with msg? := gw.msg? } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := gw.msg? } : GzWitness).ownedList)
    (fun _ => ⟨False.elim, fun h => h.2 h.1⟩) (fun _ => ⟨False.elim, fun h => h.2 h.1⟩)
    (E6.mono (mb2 := fun b => b = ob ∨ (gw.msg? = some b ∧ b ∉ gw.ownedList)) (fun _ _ h => h) (fun _ h => h)
      (fun _ h => h.elim) (fun _ h => h))
  have hmr : ∀ b, TouchesBlock [(gw.gzBid, 0, 16), (ob, 0, a), (gw.gzBid, 144, 148), (gw.gzBid, 72, 76)] b →
      b = gw.gzBid ∨ b = ob := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hxb.symm
    · exact Or.inr hxb.symm
    · exact Or.inl hxb.symm
    · exact Or.inl hxb.symm
  have hcp := @gzr_copy_rf prog.tags m m1 m2 m3 m4 m5 m6 os gw.gzBid ob a gzb hgzb hne hgo hm1 hm2 hm3 hm4 hm5 hm6
  have hGS : ∀ fld, fld ≠ "x" → fld ≠ "how" → fld ≠ "err" → fld ≠ "msg" → fld ≠ "strm" →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2 h3 h4 h5
    have hd : ∀ fd ∈ gzStateSchema.fields, fd.name = fld →
        16 ≤ fd.off ∧ (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) ∧ (76 ≤ fd.off ∨ fd.off + fd.sz ≤ 72) := by
      intro fd hmem hname
      have := List.all_eq_true.mp gzr_gzState_disj_copy fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ((((e | e) | e) | e) | e) | e
      · exact absurd (hname.symm.trans e) h1
      · exact absurd (hname.symm.trans e) h2
      · exact absurd (hname.symm.trans e) h3
      · exact absurd (hname.symm.trans e) h4
      · exact absurd (hname.symm.trans e) h5
      · exact e
    exact hcp rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd h1 h2 => by have := (hd fd h1 h2).1; omega) (fun fd h1 h2 => by have := (hd fd h1 h2).2.1; omega)
      (fun fd h1 h2 => by have := (hd fd h1 h2).2.2; omega)
  have hGNE : ∀ fld, fld = "err" ∨ fld = "msg" →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have hd : ∀ fd ∈ gzStateSchema.fields, fd.name = fld →
        16 ≤ fd.off ∧ (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) ∧ (76 ≤ fd.off ∨ fd.off + fd.sz ≤ 72) := by
      intro fd hmem hname
      have := List.all_eq_true.mp gzr_gzStateNoErr_disj fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ((e | e) | e) | e
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · exact e
    exact hcp rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd h1 h2 => by have := (hd fd h1 h2).1; omega) (fun fd h1 h2 => by have := (hd fd h1 h2).2.1; omega)
      (fun fd h1 h2 => by have := (hd fd h1 h2).2.2; omega)
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hposF : readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    have hall : gzFileSchema.fields.all (fun f => f.name != "pos" || decide (16 ≤ f.off ∧ f.off + f.sz ≤ 72)) = true := by
      decide
    have hd : ∀ fd ∈ gzFileSchema.fields, fd.name = "pos" → 16 ≤ fd.off ∧ fd.off + fd.sz ≤ 72 := by
      intro fd hmem hname
      have := List.all_eq_true.mp hall fd hmem
      rw [hname] at this; simpa using this
    exact hcp rfl hFC hFL (base := 0) (by decide) (by decide)
      (fun fd h1 h2 => by have := (hd fd h1 h2).1; omega) (fun fd h1 h2 => by have := (hd fd h1 h2).2; omega)
      (fun fd h1 h2 => by have := (hd fd h1 h2).2; omega)
  have hZS : ∀ fld, fld ≠ "avail_in" →
      readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := by
    intro fld h1
    exact hcp rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd _ _ => by omega) (fun fd hmem hname => by
        have := List.all_eq_true.mp gzr_zStream_disj_copy fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact e) (fun fd _ _ => Or.inl (by omega))
  -- `next` and `have` at `m6`
  have hFmut : ∀ {mA mB : Mem} {lo hi : Nat} {blk : Block}, MemMutRange mA mB gw.gzBid lo hi →
      mA.blocks gw.gzBid = some blk → ∀ fld, (∀ fd ∈ gzFileSchema.fields, fd.name = fld → hi ≤ 0 + fd.off ∨ 0 + fd.off + fd.sz ≤ lo) →
      readField? prog.tags mB (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags mA (.ptr gw.gzBid 0) "gzFile_s" fld :=
    fun hmut hb fld hd => gzr_rf_mut hmut hb hne rfl hFC hFL (base := 0) (by decide) (by decide) hd
  have hsmallF : ∀ fd ∈ gzFileSchema.fields, fd.off + fd.sz ≤ 24 := by
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 24)) = true := by decide
    exact fun fd hmem => of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
  have hhave6 : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r := by
    unfold readNatField? at hhv4 ⊢
    rw [hFmut hm6 hb5 "have" (fun fd h _ => by have := hsmallF fd h; omega),
      hFmut hm5 hb4 "have" (fun fd h _ => by have := hsmallF fd h; omega)]
    exact hhv4
  have hnext6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) := by
    have hd : ∀ fd ∈ gzFileSchema.fields, fd.name = "next" → 8 ≤ fd.off := by
      have hall : gzFileSchema.fields.all (fun f => f.name != "next" || decide (8 ≤ f.off)) = true := by decide
      intro fd hmem hname
      have := List.all_eq_true.mp hall fd hmem
      rw [hname] at this; simpa using this
    rw [hFmut hm6 hb5 "next" (fun fd h _ => by have := hsmallF fd h; omega),
      hFmut hm5 hb4 "next" (fun fd h _ => by have := hsmallF fd h; omega),
      hFmut hm4 hb3 "next" (fun fd h1 h2 => Or.inl (by have := hd fd h1 h2; omega)),
      readField?_congr_block prog.tags (hm3.2 _), readField?_congr_block prog.tags (hm2.2.1 _ hgo)]
    exact hnx1
  have hAI6 : readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hai5 ⊢
    rw [gzr_rf_mut hm6 hb5 hne rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136)
      (by decide) (by decide) (fun fd _ _ => Or.inl (by omega))]
    exact hai5
  have hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', m6.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u := by
    intro blk hb
    rw [hobk] at hb; cases hb
    obtain ⟨blk2, hb2, hmeta, _⟩ := hm2.2.2 obk hob1
    obtain ⟨blk', hb', hby⟩ := hob2
    rw [hb2] at hb'; cases hb'
    have e6 : m6.blocks ob = m2.blocks ob :=
      ((hm6.2.1 _ (Ne.symm hgo)).trans ((hm5.2.1 _ (Ne.symm hgo)).trans (hm4.2.1 _ (Ne.symm hgo)))).trans (hm3.2 _)
    exact ⟨blk2, e6.trans hb2, hmeta, hby⟩
  have hkeepO : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ≠ ob → m6.blocks b = m.blocks b := fun b _ h1 h2 =>
    (hm6.2.1 _ h1).trans ((hm5.2.1 _ h1).trans ((hm4.2.1 _ h1).trans ((hm3.2 _).trans ((hm2.2.1 _ h2).trans (hm1.2.1 _ h1)))))
  have hmsgC : GzrMsgOk prog.tags m6 gw.gzBid gw.msg? := by
    have hmsg := hstep.2.1.2.2.2.1
    cases hmw : gw.msg? with
    | none => rw [hmw] at hmsg; show readField? _ _ _ _ _ = _; rw [hGNE "msg" (Or.inr rfl)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmbmem : mb ∈ gw.ownedList := by simp [GzWitness.ownedList, hmw]
      have hmbS : mb ∈ gw.pathBid :: gw.msg?.toList := by simp [hmw]
      have hmb_gz : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb_ob : mb ≠ ob := gzr_ne_out_pre hnd hout (by simp [hmw])
      have e := hkeepO mb hmbmem hmb_gz hmb_ob
      exact ⟨mlen, hm_blk.congr_blocks e, strlenAt_congr_block e hm_str, by rw [hGNE "msg" (Or.inr rfl)]; exact hm_fld⟩
  have herr : ∃ e, readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧
      ((gw.msg?.isSome = true → e ≠ -4) ∧ -5 ≤ e ∧ e ≤ 0) := by
    obtain ⟨e, he, he4⟩ := gzr_err_of_inv hstep.2.1
    exact ⟨e, readIntField?_of_field_eq (hGNE "err" (Or.inl rfl)) he, he4⟩
  exact gzr_lookAt_of_copy (nm := gw.msg?) hstep hszF hpos hout hhave0 hnd
    (fun b hb hn => absurd (by simp [GzWitness.ownedList, hb]) hn) E hmr ⟨(gw.gzBid, 0, 16), by simp, rfl⟩ hobm hGS
    hposF hnext6 hhave6 hZS hAI6 hhow6 hmsgC herr hr hbound

end Zlib.Proof.Gzread
