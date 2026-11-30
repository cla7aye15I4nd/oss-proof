import Zlib.Proof.Gzread.Look.CopyChain

/-! # `gz_look` raw copy: inv facts and the `gz_room` precondition after `x.next = out; memcpy(…)`
(`Zlib.Proof.GzreadLookCopyPre`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_pos_le_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∀ x, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + ((0 : Nat) : Int) ≤ 2 ^ 63 - 1 := by
  intro x hx
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    _, _, _, _, _, _, _, _, _, _, _, _, f13, _, _, _, _, _, b6, b7, _⟩
  rw [hx] at f13; cases f13
  omega

/-- Read-branch facts of the invariant used by the raw copy. -/
theorem gzr_copy_facts_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    {sz a : Nat} {ib : BlockId} {io : Int64}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (ha : readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) (ha0 : a ≠ 0)
    (hni : readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib io)) :
    ∃ ob obk ibk o, gw.out? = some ob ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) ∧
      m.blocks ob = some obk ∧ obk.perm = .rw ∧ 2 * sz ≤ obk.size ∧ gw.in? = some ib ∧ m.blocks ib = some ibk ∧
      io = Int64.ofNat o ∧ o + a ≤ sz ∧ sz ≤ ibk.size ∧ (∀ j < a, ∃ u : UInt8, ibk.bytes (o + j) = .byte u) := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszF] at f3; cases f3
  rw [hmd] at f1; cases f1
  obtain ⟨_, inBid, outBid, _, inBlk, outBlk, hin, hout, _, hib, _, _, hisz, _, _,
    hob, _, hop, hosz, _, houf, _, _, _, _, ⟨nextIn, availIn, hni', hai, hnic⟩, _⟩ := hread ⟨hpos, rfl⟩
  rw [hni] at hni'; cases hni'
  rw [ha] at hai; cases hai
  rcases hnic with ⟨h0, _⟩ | ⟨o, ho, hoa, hby⟩
  · exact absurd h0 ha0
  · injection ho with e1 e2; subst e1
    exact ⟨outBid, outBlk, inBlk, o, hout, houf, hob, hop, hosz, hin, hib, e2, hoa, hisz, hby⟩

/-- The `GZ_READ` step precondition after `state->x.next = state->out; memcpy(out, next_in, avail_in);`. -/
theorem gzr_stepPre_copyHeadG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os : OSState} {gw : GzWitness} {ob : BlockId} {sz a : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hHA0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∨
      (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 1 ∧
        readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0))
    (hm1 : MemMutRange m m1 gw.gzBid 8 16)
    (hnx1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hm2 : MemMutRange m1 m2 ob 0 a) :
    GzReadStepPre prog gEnv m0 os0 m2 os gw := by
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hout]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  obtain ⟨b1, hb1, hm1meta, _⟩ := hm1.2.2 gzb hgzb
  have e2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hm2.2.1 _ hgo
  obtain ⟨obk, hobk, _⟩ := hstep.2.1.owned_heap ob hobmem
  have hob1 : m1.blocks ob = some obk := (hm1.2.1 _ (Ne.symm hgo)).trans hobk
  have hS : ∀ {x : Mem} {b : BlockId} {blk : Block}, x.blocks b = some blk → (x.blocks b).isSome = true :=
    fun h => by rw [h]; rfl
  have E2 := ((OSLocalEffect.refl_mr m os [(gw.gzBid, 0, 16), (ob, 0, a)]).step_range_mem (lo := 0) (hi := 16) hm1
      (hS hgzb) (by simp) (by omega) (by omega)).step_range_mem (lo := 0) (hi := a) hm2 (hS hob1) (by simp)
      (Nat.le_refl _) (Nat.le_refl _)
  have htm : ∀ b, TouchesBlock [(gw.gzBid, 0, 16), (ob, 0, a)] b → b ∈ gw.ownedList := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact hxb ▸ hgzmem
    · exact hxb ▸ hobmem
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hstep.2.2.2.1 b hb).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hRF : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 16 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 8) →
      readField? prog.tags m2 (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => by
      rw [readField?_congr_block prog.tags e2, gzr_rf_mut hm1 hgzb hne hty hc hok hoff hsm hd]
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hGall : gzStateSchema.fields.all (fun f => f.name == "x" || decide (16 ≤ f.off)) = true := by decide
  have hGS : ∀ fld, fld ≠ "x" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRF rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inl (by omega))
  have hZS : ∀ fld, readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
    hRF rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd _ _ => Or.inl (by omega))
  have hFall : gzFileSchema.fields.all (fun f => f.name == "next" || decide (16 ≤ f.off ∨ f.off + f.sz ≤ 8)) = true := by
    decide
  have hGF : ∀ fld, fld ≠ "next" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld h1 =>
    hRF rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) h1
      · omega)
  have hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ≠ ob → (∀ mb, gw.msg? = some mb → b ≠ mb) →
      m2.blocks b = m.blocks b := fun b _ h1 h2 _ => (hm2.2.1 _ h2).trans (hm1.2.1 _ h1)
  have hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m2.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨b1, e2.trans hb1, hm1meta⟩
  have hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', m2.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < 0, ∃ u : UInt8, blk'.bytes j = .byte u := fun blk hb => by
    rw [hobk] at hb; cases hb
    obtain ⟨blk2, hb2, hmeta, _⟩ := hm2.2.2 obk hob1
    exact ⟨blk2, hb2, hmeta, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m2.blocks b = m.blocks b := by
    intro b blk hb hk _
    have h1 : b ≠ gw.gzBid := fun he => by
      subst he; obtain ⟨g, hg, hgk, _⟩ := hstep.2.1.2.1; rw [hg] at hb; cases hb; rw [hgk] at hk; cases hk
    have h2 : b ≠ ob := fun he => by
      subst he; rw [hobk] at hb; cases hb
      obtain ⟨g, hg, hgk, _⟩ := hstep.2.1.owned_heap _ hobmem; rw [hobk] at hg; cases hg; rw [hgk] at hk; cases hk
    exact (hm2.2.1 _ h2).trans (hm1.2.1 _ h1)
  have hmsgC : GzrMsgOk prog.tags m2 gw.gzBid gw.msg? := by
    have hmsg := hstep.2.1.2.2.2.1
    cases hmw : gw.msg? with
    | none => rw [hmw] at hmsg; show readField? _ _ _ _ _ = _; rw [hGS "msg" (by decide)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmbmem : mb ∈ gw.ownedList := by simp [GzWitness.ownedList, hmw]
      have hmb_gz : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have hmb_ob : mb ≠ ob := gzr_ne_out_pre hnd hout (by simp [hmw])
      have e : m2.blocks mb = m.blocks mb := (hm2.2.1 _ hmb_ob).trans (hm1.2.1 _ hmb_gz)
      exact ⟨mlen, hm_blk.congr_blocks e, strlenAt_congr_block e hm_str, by rw [hGS "msg" (by decide)]; exact hm_fld⟩
  obtain ⟨err, herr, herr4⟩ := gzr_err_of_inv hstep.2.1
  have hinv : GzStateInvBase false true true prog.tags gEnv m2 { gw with msg? := gw.msg? } :=
    gzr_inv_after_copy hstep.2.1 hszF hpos hstep.2.2.1 hout hnd hkeep hgzm hobm hroG
      (fun fld h1 _ _ _ _ => hGS fld h1) (hGF "pos" (by decide))
      (by rw [readField?_congr_block prog.tags e2]; exact hnx1)
      (readNatField?_of_field_eq (hGF "have" (by decide)) hhave0) (gzr_b8_of_inv hstep.2.1 hhave0)
      (fun fld _ => hZS fld) (hHA0.imp (fun h0 => ⟨readIntField?_of_field_eq (hGS "how" (by decide)) h0, hZS _⟩)
        (fun ⟨h1, h2⟩ => ⟨readIntField?_of_field_eq (hGS "how" (by decide)) h1,
          readNatField?_of_field_eq (hZS _) h2⟩)) hmsgC
      ⟨err, readIntField?_of_field_eq (hGS "err" (by decide)) herr, herr4⟩ (Nat.zero_le _) (gzr_pos_le_of_inv hstep.2.1)
  refine ⟨OSLocalEffect.to_libGlobalsOk hstep.1 E2 (fun b hm0 _ => ⟨fun ht => hgzm0 b hm0 (htm b ht), id, id,
      fun _ => rfl⟩) (fun _ => rfl), hinv, readIntField?_of_field_eq (hGS "mode" (by decide)) hstep.2.2.1,
    hstep.2.2.2.1, fun b hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
    refine ⟨h1, h2, h3, blk, ?_, hk, hpm⟩
    have hbg : b ≠ gw.gzBid := fun he => h1 (he ▸ hgzmem)
    have hbo : b ≠ ob := fun he => h1 (he ▸ hobmem)
    exact ((hm2.2.1 _ hbo).trans (hm1.2.1 _ hbg)).trans hblk
  · intro size hs hp hmd old ho mb hmb
    refine hstep.2.2.2.2.2 size ?_ hp ?_ old ho mb ?_
    · exact readNatField?_of_field_eq (hGS "size" (by decide)).symm hs
    · exact readIntField?_of_field_eq (hGS "mode" (by decide)).symm hmd
    · rw [← hZS "msg"]; exact hmb

theorem gzr_stepPre_copyHead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os : OSState} {gw : GzWitness} {ob : BlockId} {sz a : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0)
    (hm1 : MemMutRange m m1 gw.gzBid 8 16)
    (hnx1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hm2 : MemMutRange m1 m2 ob 0 a) :
    GzReadStepPre prog gEnv m0 os0 m2 os gw :=
  gzr_stepPre_copyHeadG hstep hszF hpos hout hhave0 (Or.inl hhow0) hm1 hnx1 hm2

end Zlib.Proof.Gzread
