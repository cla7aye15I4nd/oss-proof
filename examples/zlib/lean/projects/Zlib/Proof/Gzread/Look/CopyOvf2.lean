import Zlib.Proof.Gzread.Look.CopyOvf1
import Zlib.Proof.Gzread.ErrInv2

/-! # `gz_look` raw copy, overflow branch: the pre-tied post after `gz_error(state, -3, …);
avail_in = 0; how = COPY;` (`Zlib.Proof.GzreadLookCopyOvf2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_gzState_disj_err : gzStateSchema.fields.all (fun f => f.name == "x" || f.name == "how" ||
    f.name == "err" || f.name == "msg" || f.name == "strm" || decide (136 ≤ f.off ∨ f.off + f.sz ≤ 120)) = true := by
  decide

theorem gzr_lookAt_copy_ovf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 m3 m4 mE : Mem} {os osE : OSState} {gw : GzWitness} {ob : BlockId} {sz a r : Nat}
    {hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit} {sb : BlockId} {hle : m4.nextBlock ≤ sb} {base : UInt64}
    {rv : Val}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0)
    (hm1 : MemMutRange m m1 gw.gzBid 8 16)
    (hnx1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hm2 : MemMutRange m1 m2 ob 0 a)
    (hob2 : ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u)
    (hm3 : MemBlocksUnchanged m2 m3) (hm4 : MemMutRange m3 m4 gw.gzBid 0 4)
    (hhv4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r) (hr : r ≤ sz)
    (hbound : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r : Int) ≤ 2 ^ 63 - 1)
    (hG : GzErrorCorePost prog gEnv m0 os0 (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] rv mE osE) :
    osE = os ∧ (HeapRwBlock mE gw.gzBid 248 8 ∧
      readField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0)) ∧
    ∀ m5 m6, MemMutRange mE m5 gw.gzBid 144 148 →
      readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      MemMutRange m5 m6 gw.gzBid 72 76 →
      readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "how" = some 1 →
      GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 0)) m6 osE := by
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hout]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  obtain ⟨b1, hb1, _⟩ := hm1.2.2 gzb hgzb
  have e2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hm2.2.1 _ hgo
  have hb3 : m3.blocks gw.gzBid = some b1 := (hm3.2 _).trans (e2.trans hb1)
  obtain ⟨b4, hb4, _⟩ := hm4.2.2 b1 hb3
  obtain ⟨obk, hobk, _⟩ := hstep.2.1.owned_heap ob hobmem
  have hob1 : m1.blocks ob = some obk := (hm1.2.1 _ (Ne.symm hgo)).trans hobk
  have hS : ∀ {x : Mem} {b : BlockId} {blk : Block}, x.blocks b = some blk → (x.blocks b).isSome = true :=
    fun h => by rw [h]; rfl
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  -- reads at `m4` versus `m` (fields avoiding `[0,16)`)
  have hX : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 → (∀ fd ∈ schema.fields, fd.name = fld → 16 ≤ base + fd.off) →
      readField? prog.tags m4 (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => by
      rw [gzr_rf_mut hm4 hb3 hne hty hc hok hoff hsm (fun fd h1 h2 => Or.inl (by have := hd fd h1 h2; omega)),
        readField?_congr_block prog.tags (hm3.2 _), readField?_congr_block prog.tags e2,
        gzr_rf_mut hm1 hgzb hne hty hc hok hoff hsm (fun fd h1 h2 => Or.inl (hd fd h1 h2))]
  -- the step precondition at `m2` and at `m4`
  have st2 := gzr_stepPre_copyHead hstep hszF hpos hout hhave0 hhow0 hm1 hnx1 hm2
  have hGall : gzStateSchema.fields.all (fun f => f.name == "x" || decide (16 ≤ f.off)) = true := by decide
  have hG2 : ∀ fld, fld ≠ "x" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := fun fld h1 => by
    rw [readField?_congr_block prog.tags e2, gzr_rf_mut hm1 hgzb hne rfl (gzStateSchemaComplete_of_init hI)
      (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_)]
    have := List.all_eq_true.mp hGall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with e | e
    · exact absurd (hname.symm.trans e) h1
    · exact Or.inl (by omega)
  have hF2 : ∀ fld, fld ≠ "next" → readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld h1 => by
    have hall : gzFileSchema.fields.all (fun f => f.name == "next" || decide (16 ≤ f.off ∨ f.off + f.sz ≤ 8)) = true := by
      decide
    rw [readField?_congr_block prog.tags e2, gzr_rf_mut hm1 hgzb hne rfl hFC hFL (base := 0) (by decide) (by decide)
      (fun fd hmem hname => ?_)]
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with e | e
    · exact absurd (hname.symm.trans e) h1
    · omega
  have hm24 : MemMutRange m2 m4 gw.gzBid 0 4 :=
    ⟨Nat.le_trans hm3.1 hm4.1, fun x hx => (hm4.2.1 x hx).trans (hm3.2 x),
      fun blk hb => hm4.2.2 blk ((hm3.2 _).trans hb)⟩
  obtain ⟨blk2, hblk2, hby2⟩ := hob2
  have st4 := gzr_stepPre_copyHave st2 (readNatField?_of_field_eq (hG2 "size" (by decide)) hszF) hpos hout
    (readNatField?_of_field_eq (hF2 "have" (by decide)) hhave0)
    (readIntField?_of_field_eq (hG2 "how" (by decide)) hhow0) (by rw [readField?_congr_block prog.tags e2]; exact hnx1)
    (fun blk hb j hj => by rw [hblk2] at hb; cases hb; exact hby2 j hj) hm24 hhv4 hr
    (fun x hx => hbound x (readIntField?_of_field_eq (hF2 "pos" (by decide)).symm hx))
  -- the string literal and `gz_error`
  obtain ⟨hro, _⟩ := gzr_ovfStr_alloc (base := base) hle hsz
  generalize allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = mS at hro hG
  have hSe : ∀ b blk, m4.blocks b = some blk → mS.blocks b = m4.blocks b :=
    fun b blk hb => hro.2.1 b (lt_nextBlock_of_some hb)
  have hown4 : ∀ b ∈ gw.ownedList, ∃ blk, m4.blocks b = some blk := fun b hb =>
    let ⟨blk, hb', _⟩ := st4.2.1.owned_heap b hb; ⟨blk, hb'⟩
  have hinvS : GzStateInvBase false true true prog.tags gEnv mS gw :=
    GzStateInvBase.congr_blocks (fun b hb => let ⟨blk, hb'⟩ := hown4 b hb; hSe b blk hb')
      (fun b blk hb _ _ => hSe b blk hb) st4.2.1
  have hlibS := gzL_libGlobalsOk_roExt st4.1 hro
  have hSg : mS.blocks gw.gzBid = m4.blocks gw.gzBid := hSe _ _ hb4
  have hmodeS : readIntField? prog.tags mS (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [readIntField?_congr_block prog.tags hSg]; exact st4.2.2.1
  obtain ⟨nm, hos3, effG, hinv3, hnm, _, hpG, hpS, hpF⟩ :=
    gzErr_after_gzError hI hlibS hinvS st4.2.2.2.1 hmodeS (by decide) hG
  subst osE
  refine ⟨rfl, ⟨hinv3.2.1, let ⟨_, _, _, hp⟩ := hinv3.2.2.1; hp⟩, fun m5 m6 hm5 hai5 hm6 hhow6 => ?_⟩
  have hnd2 := hinv3.1
  have hnmF' : ∀ b, nm = some b → (mS.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
    intro b hb; subst hb; exact hnm
  have E4 := ((((OSLocalEffect.refl_mr m os [(gw.gzBid, 0, 16), (ob, 0, a)]).step_range_mem (lo := 0) (hi := 16) hm1
      (hS hgzb) (by simp) (by omega) (by omega)).step_range_mem (lo := 0) (hi := a) hm2 (hS hob1) (by simp)
      (Nat.le_refl _) (Nat.le_refl _)).step_range_mem (lo := 0) (hi := 16) (gzr_mmr_of_unchanged hm3 gw.gzBid)
      (hS (e2.trans hb1)) (by simp) (Nat.le_refl _) (by omega)).step_range_mem (lo := 0) (hi := 16) hm4 (hS hb3)
      (by simp) (Nat.le_refl _) (by omega)
  have EG := (E4.step_roExt_gen hro).trans effG
  obtain ⟨gE, hgE, _⟩ := hinv3.2.1
  obtain ⟨g5, hg5, _⟩ := hm5.2.2 gE hgE
  have ET := ((OSLocalEffect.refl_mr mE os [(gw.gzBid, 144, 148), (gw.gzBid, 72, 76)]).step_range_mem (lo := 144)
      (hi := 148) hm5 (hS hgE) (by simp) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem (lo := 72) (hi := 76) hm6
      (hS hg5) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have EF := EG.trans ET
  have hnotm : ∀ b, nm = some b → m.blocks b = none := by
    intro b hb
    have h1 := (hnmF' b hb).1
    cases hmb : m.blocks b with
    | none => rfl
    | some blk =>
      exfalso
      cases hm4b : m4.blocks b with
      | none =>
        rcases E4.2.2.2.2.2.2.2.2.1 b blk hmb hm4b with h | ⟨_, h⟩
        · exact h
        · exact h rfl
      | some blk4 => rw [hSe b blk4 hm4b, hm4b] at h1; cases h1
  have hnotown : ∀ b, nm = some b → b ∉ gw.ownedList := fun b hb hm => by
    obtain ⟨blk, hblk, _⟩ := hstep.2.1.owned_heap b hm; rw [hnotm b hb] at hblk; cases hblk
  have hmemNm : ∀ b, nm = some b → b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun b hb => by
    rw [hb]; exact (gw_perm_set_msg gw b).mem_iff.mpr (by simp)
  have E' := EF.mono (mb2 := fun b => b = ob ∨ (nm = some b ∧ b ∉ gw.ownedList))
    (a2 := fun b => b ∈ ({ gw with msg? := nm } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
    (fun _ _ h => h) (fun _ h => h)
    (by
      rintro b ((h | h | ⟨_, h⟩) | h | ⟨_, (⟨h, _⟩ | h)⟩)
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · exact Or.inr ⟨h, hnotown b h⟩)
    (by
      rintro b (⟨(⟨h, _⟩ | h), _⟩ | h)
      · exact h.elim
      · exact ⟨hmemNm b h, hnotown b h⟩
      · exact h.elim)
  have E := gzAv_osEff_congr (a2 := fun b => b ∈ ({ gw with msg? := nm } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := nm } : GzWitness).ownedList)
    (fun _ => Iff.rfl) (fun b => ⟨fun hf => ?f1, fun hh => ?f2⟩) E'
  case f1 =>
    rcases hf with ((h | ⟨hm, _⟩) | ⟨h, _⟩)
    · exact h.elim
    · refine ⟨by simp [GzWitness.ownedList, hm], fun h' => ?_⟩
      rcases gw_mem_set_msg h' with h4 | h4
      · exact gw_msg_not_mem_none hnd hm h4
      · exact hnotown b h4 (by simp [GzWitness.ownedList, hm])
    · exact h.elim
  case f2 =>
    obtain ⟨h1, h2⟩ := hh
    have h1' : b ∈ ({ gw with msg? := gw.msg? } : GzWitness).ownedList := h1
    rcases gw_mem_set_msg h1' with h3 | h3
    · exact absurd (gw_mem_of_none (nm := nm) h3) h2
    · obtain ⟨blk, hb', _⟩ := hstep.2.1.owned_heap b h1
      exact Or.inl (Or.inr ⟨h3, by simp [hb']⟩)
  have hmr : ∀ b, TouchesBlock ((([(gw.gzBid, 0, 16), (ob, 0, a)] ++ [(gw.gzBid, 120, 136)]) ++
      [(gw.gzBid, 144, 148), (gw.gzBid, 72, 76)])) b → b = gw.gzBid ∨ b = ob := by
    rintro b ⟨x, hx, hxb⟩
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with ((rfl | rfl) | rfl) | rfl | rfl
    · exact Or.inl hxb.symm
    · exact Or.inr hxb.symm
    · exact Or.inl hxb.symm
    · exact Or.inl hxb.symm
    · exact Or.inl hxb.symm
  -- field transfers `m6 ← mE ← mS ← m4`
  have hneS : gw.gzBid ≠ os.errnoBlk := hne
  have hnfG : ¬ (gw.msg? = some gw.gzBid) := fun hm => by
    simp only [GzWitness.ownedList, hm] at hnd
    simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hgS : mS.blocks gw.gzBid = some b4 := hSg.trans hb4
  have hY : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 148 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 144) →
      (∀ fd ∈ schema.fields, fd.name = fld → 76 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 72) →
      (∀ fd ∈ schema.fields, fd.name = fld → 136 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 120) →
      readField? prog.tags m6 (.ptr gw.gzBid off) st fld = readField? prog.tags m4 (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm h5 h6 hE => by
      rw [gzr_rf_mut hm6 hg5 hne hty hc hok hoff hsm h6, gzr_rf_mut hm5 hgE hne hty hc hok hoff hsm h5,
        gzAv_readField_pres effG hgS hneS hnfG (fun _ => rfl) hty hc hok hoff hsm hE, readField?_congr_block prog.tags hSg]
  have hdG : ∀ fld, fld ≠ "x" → fld ≠ "how" → fld ≠ "err" → fld ≠ "msg" → fld ≠ "strm" → ∀ fd ∈ gzStateSchema.fields,
      fd.name = fld → (16 ≤ fd.off ∧ (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) ∧ (76 ≤ fd.off ∨ fd.off + fd.sz ≤ 72)) ∧
        (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) := by
    intro fld h1 h2 h3 h4 h5 fd hmem hname
    have A := List.all_eq_true.mp gzr_gzState_disj_copy fd hmem
    have B := List.all_eq_true.mp gzr_gzState_disj_err fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at A B
    rw [hname] at A B
    rcases A with ((((e | e) | e) | e) | e) | e
    · exact absurd e h1
    · exact absurd e h2
    · exact absurd e h3
    · exact absurd e h4
    · exact absurd e h5
    · rcases B with ((((e' | e') | e') | e') | e') | e'
      · exact absurd e' h1
      · exact absurd e' h2
      · exact absurd e' h3
      · exact absurd e' h4
      · exact absurd e' h5
      · exact ⟨e, e'⟩
  have hGS : ∀ fld, fld ≠ "x" → fld ≠ "how" → fld ≠ "err" → fld ≠ "msg" → fld ≠ "strm" →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2 h3 h4 h5
    have hd := hdG fld h1 h2 h3 h4 h5
    rw [hY rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd a b => by have := (hd fd a b).1.2.1; omega) (fun fd a b => by have := (hd fd a b).1.2.2; omega)
      (fun fd a b => by have := (hd fd a b).2; omega),
      hX rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd a b => by have := (hd fd a b).1.1; omega)]
  have hsmallF : ∀ fd ∈ gzFileSchema.fields, fd.off + fd.sz ≤ 24 := by
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 24)) = true := by decide
    exact fun fd hmem => of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
  have hYF : ∀ fld, readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld =>
    hY rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd h _ => by have := hsmallF fd h; omega)
      (fun fd h _ => by have := hsmallF fd h; omega) (fun fd h _ => by have := hsmallF fd h; omega)
  have hposF : readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    have hall : gzFileSchema.fields.all (fun f => f.name != "pos" || decide (16 ≤ f.off)) = true := by decide
    rw [hYF, hX rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hall fd hmem; rw [hname] at this; simpa using this)]
  have hnext6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) := by
    have hall : gzFileSchema.fields.all (fun f => f.name != "next" || decide (8 ≤ f.off)) = true := by decide
    rw [hYF, gzr_rf_mut hm4 hb3 hne rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => Or.inl (by
      have := List.all_eq_true.mp hall fd hmem; rw [hname] at this; simp at this; omega)),
      readField?_congr_block prog.tags (hm3.2 _), readField?_congr_block prog.tags e2]
    exact hnx1
  have hhave6 : readNatField? prog.tags m6 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r := by
    unfold readNatField? at hhv4 ⊢; rw [hYF]; exact hhv4
  have hZS : ∀ fld, fld ≠ "avail_in" →
      readField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := by
    intro fld h1
    rw [hY rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp gzr_zStream_disj_copy fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact e) (fun fd _ _ => Or.inl (by omega)) (fun fd _ _ => Or.inl (by omega)),
      hX rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
        (fun fd _ _ => by omega)]
  have hAI6 : readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hai5 ⊢
    rw [gzr_rf_mut hm6 hg5 hne rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136)
      (by decide) (by decide) (fun fd _ _ => Or.inl (by omega))]
    exact hai5
  have hME : ∀ fld, fld = "err" ∨ fld = "msg" →
      readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have hd : ∀ fd ∈ gzStateSchema.fields, fd.name = fld →
        (148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) ∧ (76 ≤ fd.off ∨ fd.off + fd.sz ≤ 72) := by
      intro fd hmem hname
      have := List.all_eq_true.mp gzr_gzStateNoErr_disj fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ((e | e) | e) | e
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · rcases hf with rfl | rfl <;> exact absurd (hname.symm.trans e) (by decide)
      · exact e.2
    rw [gzr_rf_mut hm6 hg5 hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0)
      (by decide) (by decide) (fun fd a b => by have := (hd fd a b).2; omega),
      gzr_rf_mut hm5 hgE hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0)
      (by decide) (by decide) (fun fd a b => by have := (hd fd a b).1; omega)]
  have hmsgC : GzrMsgOk prog.tags m6 gw.gzBid nm := by
    have hmsgE := hinv3.2.2.2.1
    cases hnmv : nm with
    | none =>
      rw [hnmv] at hmsgE
      show readField? _ _ _ _ _ = _
      rw [hME "msg" (Or.inr rfl)]; exact hmsgE
    | some mb =>
      rw [hnmv] at hmsgE
      obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsgE
      have hmbgz : mb ≠ gw.gzBid := fun he => hnotown mb hnmv (he ▸ hgzmem)
      have e6 : m6.blocks mb = mE.blocks mb := (hm6.2.1 _ hmbgz).trans (hm5.2.1 _ hmbgz)
      exact ⟨mlen, hm_blk.congr_blocks e6, strlenAt_congr_block e6 hm_str,
        by rw [hME "msg" (Or.inr rfl)]; exact hm_fld⟩
  have herr : ∃ e, readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧
      ((nm.isSome = true → e ≠ -4) ∧ -5 ≤ e ∧ e ≤ 0) := by
    obtain ⟨e, he, he4⟩ := gzr_err_of_inv hinv3
    exact ⟨e, readIntField?_of_field_eq (hME "err" (Or.inl rfl)) he, he4⟩
  have hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', m6.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u := by
    intro blk hb
    rw [hobk] at hb; cases hb
    obtain ⟨blk2', hb2', hmeta, _⟩ := hm2.2.2 obk hob1
    rw [hblk2] at hb2'; cases hb2'
    have e4 : m4.blocks ob = m2.blocks ob := (hm4.2.1 _ (Ne.symm hgo)).trans (hm3.2 _)
    have eS : mS.blocks ob = m4.blocks ob := hSe _ _ (e4.trans hblk2)
    have hob_msg : ¬ (gw.msg? = some ob) := fun hm => (gzr_ne_out_pre hnd hout (b := ob) (by simp [hm])) rfl
    have hobne : ob ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hobmem).2
    have eE : mE.blocks ob = mS.blocks ob := effG.2.2.2.2.1 ob (by rw [eS, e4, hblk2]; rfl)
      (fun ⟨x, hx, hxb⟩ => by simp only [List.mem_singleton] at hx; subst hx; exact hgo hxb) id hob_msg hobne
      (fun _ => rfl)
    have e6 : m6.blocks ob = mE.blocks ob := (hm6.2.1 _ (Ne.symm hgo)).trans (hm5.2.1 _ (Ne.symm hgo))
    exact ⟨blk2, e6.trans (eE.trans (eS.trans (e4.trans hblk2))), hmeta, hby2⟩
  exact gzr_lookAt_of_copy (nm := nm) hstep hszF hpos hout hhave0 hnd2
    (fun b hb _ => ⟨by rw [hnotm b hb]; rfl, (hnmF' b hb).2.1, (hnmF' b hb).2.2⟩) E hmr
    ⟨(gw.gzBid, 0, 16), by simp, rfl⟩ hobm hGS hposF hnext6 hhave6 hZS hAI6 hhow6 hmsgC herr hr hbound

end Zlib.Proof.Gzread
