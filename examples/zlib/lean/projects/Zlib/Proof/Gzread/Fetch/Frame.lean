import Zlib.Proof.Gzread.Fetch.Gzip2
import Zlib.Proof.Gzread.Look.CopyPre

/-! # `gz_fetch`, `GZIP` arm: the step precondition after the `strm->avail_out` / `strm->next_out`
stores (`GzrStrmOutFrame`) (`Zlib.Proof.GzreadFetchFrame`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `gz_state` invariant in read mode with `size > 0` is unaffected by stores that keep every
`gz_state` field except `strm`, every `gzFile_s` field, every `z_stream` field except `next_out` /
`avail_out`, and every block other than the state block. -/
theorem gzr_inv_strmOut {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m mF : Mem} {gw : GzWitness} {sz : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hkeep : ∀ b, b ≠ gw.gzBid → mF.blocks b = m.blocks b)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hGS : ∀ fld, fld ≠ "strm" →
      readField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hGF : ∀ fld, readField? tags mF (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hZS : ∀ fld, fld ≠ "next_out" → fld ≠ "avail_out" →
      readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" fld = readField? tags m (.ptr gw.gzBid 136) "z_stream_s" fld) :
    GzStateInvBase tP cX cI tags gEnv mF gw := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → mF.blocks b = m.blocks b := by
    intro b blk hb hk _
    refine hkeep b (fun he => ?_)
    subst he; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk
  have hmsgC : GzrMsgOk tags mF gw.gzBid gw.msg? := by
    have hmsg := h.2.2.2.1
    cases hmw : gw.msg? with
    | none => rw [hmw] at hmsg; show readField? _ _ _ _ _ = _; rw [hGS "msg" (by decide)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_gz : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd0; exact (List.nodup_cons.mp hnd0).1 (by simp)
      have e := hkeep mb hmb_gz
      exact ⟨mlen, hm_blk.congr_blocks e, strlenAt_congr_block e hm_str, by rw [hGS "msg" (by decide)]; exact hm_fld⟩
  have hRI : ∀ {fld z}, fld ≠ "strm" →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf) h
  have hRN : ∀ {fld z}, fld ≠ "strm" →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf) h
  have hpa := hkeep gw.pathBid hpa_ne
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, _, hrest⟩
  refine ⟨hnd0, ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
    ⟨plen, hpb.congr_blocks hpa, strlenAt_congr_block hpa hps,
      by rw [hGS "path" (by decide)]; exact hpf⟩, ?_, ?_⟩
  · exact hmsgC
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  obtain ⟨junk, how, start, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr rfl
  obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout', hst0, hib, hik, hip, hisz, hial, hinf,
    hob, hok, hop, hosz, hoal, houf, hisi, hacc, hhead, ⟨smsg, hsm, hsmc⟩, ⟨nextIn, availIn, hni, hai, hnic⟩, hcx⟩ :=
    hread ⟨hpos, rfl⟩
  have hinS : inBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hin]
  have houS : outBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hout']
  have hik4 := hkeep inBid (gw_owned_other_ne hnd0 hinS).2.1
  have hob4 := hkeep outBid (gw_owned_other_ne hnd0 houS).2.1
  have hstk : ∀ b, b ∈ iw0.ownedList → mF.blocks b = m.blocks b := fun b hb => by
    have hbS : b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by
      simp only [List.mem_append, hst0, GzWitness.streamOwnedList]; exact Or.inr hb
    exact hkeep b (gw_owned_other_ne hnd0 hbS).2.1
  have hAI : readNatField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" := by
    unfold readNatField?; rw [hZS "avail_in" (by decide) (by decide)]
  refine ⟨7247, fd, sz, want, direct, again, past, level, strategy, skip, err, xHave, xPos,
    hRI (by decide) hmodeF, hRI (by decide) f2, hRN (by decide) hszF, hRN (by decide) f4, hRI (by decide) f5,
    hRI (by decide) f6, hRI (by decide) f7, hRI (by decide) f8, hRI (by decide) f9, hRI (by decide) f10,
    hRI (by decide) f11, readNatField?_of_field_eq (hGF "have") f12, readIntField?_of_field_eq (hGF "pos") f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun _ => ?_, fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
  · exact ⟨junk, how, start, eof, hRI (by decide) j1, hRI (by decide) j2, hRI (by decide) j3, hRI (by decide) j4,
      js, jj, jh0, jh1, fun h1 => by rw [hAI]; exact jhow h1, fun he => (jeof he).imp id (fun x => by rw [hAI]; exact x)⟩
  · refine ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout', hst0, hik4.trans hib, hik, hip, hisz, hial,
      by rw [hGS "in" (by decide)]; exact hinf,
      hob4.trans hob, hok, hop, hosz, hoal,
      by rw [hGS "out" (by decide)]; exact houf,
      InflateStateInv.congr_blocks rfl hstk ⟨hZS "state" (by decide) (by decide), hZS "zalloc" (by decide) (by decide),
        hZS "zfree" (by decide) (by decide), hZS "opaque" (by decide) (by decide)⟩
        (fun b blk hb hk hp => hroG b blk hb hk hp) hisi, ?_,
      (readField?_congr_block tags (hstk iw0.stBid (by simp [InflateWitness.ownedList]))).trans hhead,
      ⟨smsg, (hZS "msg" (by decide) (by decide)).trans hsm, hsmc.imp id (fun ⟨mb, mblk, e, hb, hk, hp, mlen, hs⟩ =>
        have hm := hroG mb mblk hb hk hp; ⟨mb, mblk, e, hm.trans hb, hk, hp, mlen, strlenAt_congr_block hm hs⟩)⟩,
      ⟨nextIn, availIn, (hZS "next_in" (by decide) (by decide)).trans hni, by rw [hAI]; exact hai, hnic⟩,
      fun hc => (hcx hc).imp id (Or.imp id (fun ⟨xOff, hn, hb, hy⟩ => ⟨xOff, (hGF "next").trans hn, hb, hy⟩))⟩
    obtain ⟨⟨t1, e1⟩, ⟨t2, e2⟩, ⟨t3, e3⟩, ⟨t4, e4⟩⟩ := hacc
    exact ⟨⟨t1, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) e1⟩,
      ⟨t2, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) e2⟩,
      ⟨t3, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) e3⟩,
      ⟨t4, readIntField?_of_field_eq (hZS _ (by decide) (by decide)) e4⟩⟩

theorem gzr_strmOutFrame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzrStrmOutFrame prog gEnv m0 os0 := by
  intro m m' os gw hstep hhow hm
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  obtain ⟨b1, hb1, hm1meta, _⟩ := hm.2.2 gzb hgzb
  have E := (OSLocalEffect.refl_mr m os [(gw.gzBid, 160, 172)]).step_range_mem (lo := 160) (hi := 172) hm
    (by rw [hgzb]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have htm : ∀ b, TouchesBlock [(gw.gzBid, 160, 172)] b → b ∈ gw.ownedList := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx; exact hxb ▸ hgzmem
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hstep.2.2.2.1 b hb).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hRS : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 172 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 160) →
      readField? prog.tags m' (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => gzr_rf_mut hm hgzb hne hty hc hok hoff hsm hd
  have hGall : gzStateSchema.fields.all (fun f => f.name == "strm" || decide (f.off + f.sz ≤ 160)) = true := by decide
  have hGS : ∀ fld, fld ≠ "strm" → readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRS rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inr (by omega))
  have hZall : zStreamSchema.fields.all (fun f => f.name == "next_out" || f.name == "avail_out" ||
      decide (172 ≤ 136 + f.off ∨ 136 + f.off + f.sz ≤ 160)) = true := by decide
  have hZS : ∀ fld, fld ≠ "next_out" → fld ≠ "avail_out" → readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld h1 h2 =>
    hRS rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hZall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with (e | e) | e
        · exact absurd (hname.symm.trans e) h1
        · exact absurd (hname.symm.trans e) h2
        · exact e)
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hFall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 160)) = true := by decide
  have hGF : ∀ fld, readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld =>
    hRS rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem _ => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [decide_eq_true_eq] at this
      omega)
  obtain ⟨sz, _, _, hszF, hpos, _⟩ := gzr_copy_state_facts hstep.2.1 hstep.2.2.1 hhow (by decide)
  have hinv := gzr_inv_strmOut hstep.2.1 hstep.2.2.1 hszF hpos (fun b hb => hm.2.1 b hb)
    (fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨b1, hb1, hm1meta⟩) hGS hGF hZS
  refine ⟨OSLocalEffect.to_libGlobalsOk hstep.1 E (fun b hm0 _ => ⟨fun ht => hgzm0 b hm0 (htm b ht), id, id,
      fun _ => rfl⟩) (fun _ => rfl), hinv, readIntField?_of_field_eq (hGS "mode" (by decide)) hstep.2.2.1,
    hstep.2.2.2.1, fun b hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
    refine ⟨h1, h2, h3, blk, ?_, hk, hpm⟩
    have hbg : b ≠ gw.gzBid := fun he => h1 (he ▸ hgzmem)
    exact (hm.2.1 _ hbg).trans hblk
  · intro size hs hp hmd old ho mb hmb
    refine hstep.2.2.2.2.2 size ?_ hp ?_ old ho mb ?_
    · exact readNatField?_of_field_eq (hGS "size" (by decide)).symm hs
    · exact readIntField?_of_field_eq (hGS "mode" (by decide)).symm hmd
    · rw [← hZS "msg" (by decide) (by decide)]; exact hmb

end Zlib.Proof.Gzread
