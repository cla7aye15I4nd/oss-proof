import Zlib.Proof.Gzread.Look.CopyVC
import Zlib.Proof.Gzread.Look.OomPre

/-! # `gz_look` raw copy, overflow branch: the `gz_error` precondition after `x.have = gz_room(…)`
(`Zlib.Proof.GzreadLookCopyOvf1`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_ovfStr_alloc {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨gzLookOvfStr.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
  have hstr : m'.strlenAt bid 0 = some gzLookOvfStr.utf8ByteSize := by
    let p := m.alloc (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some gzLookOvfStr.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, Or.inr ⟨bid, 0, _, rfl, hstr⟩⟩

theorem gzr_ovfPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m2 : Mem} {os2 : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m2 os2 gw)
    (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64) :
    GzErrorCorePre prog gEnv m0 os0 (allocAt m2 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] := by
  obtain ⟨hro, hcs⟩ := gzr_ovfStr_alloc (base := base) hle hsz
  exact gzErrorCorePre_after_strLit (gzErrorCorePre_of_inv _ hstep.1 hstep.2.1 hstep.2.2.2.1) hro
    (m2.fresh sb hle) hcs

/-- The `GZ_READ` step precondition after `state->x.have = r` (from the one before, with `next = out`). -/
theorem gzr_stepPre_copyHave {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {gw : GzWitness} {ob : BlockId} {sz r : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0)
    (hnx : readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hobB : ∀ blk, m.blocks ob = some blk → ∀ j < r, ∃ u : UInt8, blk.bytes j = .byte u)
    (hm1 : MemMutRange m m1 gw.gzBid 0 4)
    (hhv1 : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r) (hr : r ≤ sz)
    (hbound : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r : Int) ≤ 2 ^ 63 - 1) :
    GzReadStepPre prog gEnv m0 os0 m1 os gw := by
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hout]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  obtain ⟨b1, hb1, hm1meta, _⟩ := hm1.2.2 gzb hgzb
  have hS : ∀ {x : Mem} {b : BlockId} {blk : Block}, x.blocks b = some blk → (x.blocks b).isSome = true :=
    fun h => by rw [h]; rfl
  have E1 := (OSLocalEffect.refl_mr m os [(gw.gzBid, 0, 4)]).step_range_mem (lo := 0) (hi := 4) hm1
      (hS hgzb) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have htm : ∀ b, TouchesBlock [(gw.gzBid, 0, 4)] b → b ∈ gw.ownedList := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx; exact hxb ▸ hgzmem
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hstep.2.2.2.1 b hb).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hRF : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 4 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 0) →
      readField? prog.tags m1 (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => gzr_rf_mut hm1 hgzb hne hty hc hok hoff hsm hd
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hGall : gzStateSchema.fields.all (fun f => f.name == "x" || decide (4 ≤ f.off)) = true := by decide
  have hGS : ∀ fld, fld ≠ "x" → readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRF rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inl (by omega))
  have hZS : ∀ fld, readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
    hRF rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd _ _ => Or.inl (by omega))
  have hFall : gzFileSchema.fields.all (fun f => f.name == "have" || decide (4 ≤ f.off)) = true := by decide
  have hGF : ∀ fld, fld ≠ "have" → readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld h1 =>
    hRF rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) h1
      · omega)
  have hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ≠ ob → (∀ mb, gw.msg? = some mb → b ≠ mb) →
      m1.blocks b = m.blocks b := fun b _ h1 _ _ => hm1.2.1 _ h1
  have hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m1.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨b1, hb1, hm1meta⟩
  have hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', m1.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u := fun blk hb =>
    ⟨blk, (hm1.2.1 _ (Ne.symm hgo)).trans hb, ⟨rfl, rfl, rfl, rfl, rfl⟩, hobB blk hb⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m1.blocks b = m.blocks b := by
    intro b blk hb hk _
    have h1 : b ≠ gw.gzBid := fun he => by
      subst he; obtain ⟨g, hg, hgk, _⟩ := hstep.2.1.2.1; rw [hg] at hb; cases hb; rw [hgk] at hk; cases hk
    exact hm1.2.1 _ h1
  have hmsgC : GzrMsgOk prog.tags m1 gw.gzBid gw.msg? := by
    have hmsg := hstep.2.1.2.2.2.1
    cases hmw : gw.msg? with
    | none => rw [hmw] at hmsg; show readField? _ _ _ _ _ = _; rw [hGS "msg" (by decide)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
      have hmb_gz : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
      have e : m1.blocks mb = m.blocks mb := hm1.2.1 _ hmb_gz
      exact ⟨mlen, hm_blk.congr_blocks e, strlenAt_congr_block e hm_str, by rw [hGS "msg" (by decide)]; exact hm_fld⟩
  obtain ⟨err, herr, herr4⟩ := gzr_err_of_inv hstep.2.1
  have hinv : GzStateInvBase false true true prog.tags gEnv m1 { gw with msg? := gw.msg? } :=
    gzr_inv_after_copy hstep.2.1 hszF hpos hstep.2.2.1 hout hnd hkeep hgzm hobm hroG
      (fun fld h1 _ _ _ _ => hGS fld h1) (hGF "pos" (by decide))
      (by rw [hGF "next" (by decide)]; exact hnx) hhv1 (gzr_b8_of_inv hstep.2.1 hhave0)
      (fun fld _ => hZS fld) (Or.inl ⟨readIntField?_of_field_eq (hGS "how" (by decide)) hhow0, hZS _⟩) hmsgC
      ⟨err, readIntField?_of_field_eq (hGS "err" (by decide)) herr, herr4⟩ hr hbound
  refine ⟨OSLocalEffect.to_libGlobalsOk hstep.1 E1 (fun b hm0 _ => ⟨fun ht => hgzm0 b hm0 (htm b ht), id, id,
      fun _ => rfl⟩) (fun _ => rfl), hinv, readIntField?_of_field_eq (hGS "mode" (by decide)) hstep.2.2.1,
    hstep.2.2.2.1, fun b hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
    refine ⟨h1, h2, h3, blk, ?_, hk, hpm⟩
    have hbg : b ≠ gw.gzBid := fun he => h1 (he ▸ hgzmem)
    exact (hm1.2.1 _ hbg).trans hblk
  · intro size hs hp hmd old ho mb hmb
    refine hstep.2.2.2.2.2 size ?_ hp ?_ old ho mb ?_
    · exact readNatField?_of_field_eq (hGS "size" (by decide)).symm hs
    · exact readIntField?_of_field_eq (hGS "mode" (by decide)).symm hmd
    · rw [← hZS "msg"]; exact hmb

end Zlib.Proof.Gzread
