import Zlib.Proof.Gzread.Rd.Loop.Loop57
import Zlib.Proof.Gzread.Fetch.Frame

/-! # `gz_read` loop: the `GZIP` arm with the accounting and the back edge (`Zlib.Proof.GzreadRdLoop58`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_decompArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {cd : CallContract}
    (hcd : contracts "gz_decomp" = some cd) (hsym : cd.sym = "gz_decomp") (hret : cd.retTy = .int .i32)
    (hpt : cd.paramTys = gzreadTU_fn_gz_decomp.params.map (·.ty)) (hva : cd.variadic = false)
    (HCD : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzDecompPre prog gEnv m0 os0 mS osS args →
      cd.pre mS osS args ∧ ∀ rv m'' os'', cd.post mS osS args rv m'' os'' →
        Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0 mS osS args rv m'' os'') :
    GzrdDecompArmObl strict prog contracts gEnv m0 os0 := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle hpos hgz hB
  obtain ⟨hND, hhow, sz, hsz, hszp, h2sz⟩ := hB
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2.1 (hbud hs))
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have hI := h
  have S := hHR.1
  obtain ⟨x, hx⟩ := gzrd_pos_exists S.2.1
  have hxr : x + r.toNat ≤ 2 ^ 63 - 1 := hpos x (by rw [← hgz]; exact hx)
  obtain ⟨sblkR, hsbR, _, hskR, _⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgzbid1 : gw1.gzBid ≠ bid := by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    exact gzrd_ne_of_stack h1 hsbR hskR (by rw [h2]; decide)
  have hgzbid : gw.gzBid ≠ bid := by rw [← hgz]; exact hgzbid1
  have hd := hHR.2.2.2.2.2.2.2.2.2.2.2.1
  have hbgz : bb ≠ gw1.gzBid := fun he => hd (Or.inl (by rw [he]; simp [GzWitness.ownedList]))
  have hne : gw1.gzBid ≠ os1.errnoBlk := by
    rw [S.1.2.2.errnoBlkEq]; exact (S.2.2.2.1 gw1.gzBid (by simp [GzWitness.ownedList])).2
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S.2.1.2.1
  have hrwR : HeapRwBlock mR gw1.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  obtain ⟨-, -, -, hpathR⟩ := S.2.1.2.2.1
  have hz : StructAt prog.tags mR gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    rw [← hgz]; exact gzStrm_structAt h (gzState_to_structAt_empty h hrwR hpathR)
  have hsz8 := Zlib.Proof.Gzread.gzr_size_ge8 S.2.1 hsz hszp
  obtain ⟨b', o', bblk, hp', hbbR, hbrw, hbin⟩ := hHR.2.2.2.2.2.2.2.2.2.2.1
  cases hp'
  have hrl : r.toNat ≤ lenC.toNat := Nat.le_trans hle (Nat.min_le_left _ _)
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk]
  refine gzrd_decomp_vc h hcd hsym hret hpt hva hHR.2.2.2.2.2.2.2.2.2.2.2.2.1 hrR hz hgzbid (fun mS hmutRS hzS => ?_)
  have hmutRS1 : MemMutRange mR mS gw1.gzBid 160 172 := by rw [hgz]; exact hmutRS
  have SS := Zlib.Proof.Gzread.gzr_strmOutFrame _ _ _ _ S hhow hmutRS1
  have hRS : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 172 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 160) →
      readField? prog.tags mS (.ptr gw1.gzBid off) st fld = readField? prog.tags mR (.ptr gw1.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => Zlib.Proof.Gzread.gzr_rf_mut hmutRS1 hgzb hne hty hc hok hoff hsm hd
  have hGall : gzStateSchema.fields.all (fun f => f.name == "strm" || decide (f.off + f.sz ≤ 160)) = true := by decide
  have hG4 : ∀ fld, fld ≠ "strm" → readField? prog.tags mS (.ptr gw1.gzBid 0) "gz_state" fld =
      readField? prog.tags mR (.ptr gw1.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRS rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inr (by omega))
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hFall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 160)) = true := by decide
  have hF4 : ∀ fld, readField? prog.tags mS (.ptr gw1.gzBid 0) "gzFile_s" fld =
      readField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" fld := fun fld =>
    hRS rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem _ => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [decide_eq_true_eq] at this
      omega)
  have hhowS := readIntField?_of_field_eq (hG4 "how" (by decide)) hhow
  have hszS := readNatField?_of_field_eq (hG4 "size" (by decide)) hsz
  have hhaveS := readNatField?_of_field_eq (hF4 "have") hND.1
  have hposS := readIntField?_of_field_eq (hF4 "pos") hx
  have hnoS : readField? prog.tags mS (.ptr gw1.gzBid 136) "z_stream_s" "next_out" = some (.ptr bb boffC) := by
    rw [hgz]; exact gzrd_structAt_readField hzS rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have haoS : readNatField? prog.tags mS (.ptr gw1.gzBid 136) "z_stream_s" "avail_out" = some r.toNat := by
    rw [hgz]; unfold readNatField?
    rw [gzrd_structAt_readField (v := Val.int .u32 r) hzS rfl (by gz_schema_field_tac) (by simp [FieldVals.set])]; rfl
  have hbbS : mS.blocks bb = mR.blocks bb := hmutRS1.2.1 bb hbgz
  have hpre : GzDecompPre prog gEnv m0 os0 mS os1 [.ptr gw.gzBid 0] := by
    refine ⟨gw1, sz, r.toNat, .ptr bb boffC, by rw [hgz], SS, hszS, hsz8, hhowS, hnoS, haoS, by omega,
      ⟨bb, boffC, bblk, rfl, hbbS.trans hbbR, hbrw, ?_⟩, ?_, hhaveS, fun xP hxP => ?_⟩
    · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbin ⊢
      exact ⟨hbin.1, Nat.le_trans (Nat.add_le_add_left hrl _) hbin.2⟩
    · intro b hb
      simp only [PtrBlock, Option.some.injEq] at hb
      subst hb
      intro hc
      apply hd
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h1]; simp [GzWitness.ownedList])
      · exact Or.inl (by rw [h1]; simp [GzWitness.ownedList])
      · exact Or.inl (by simp [GzWitness.ownedList, h1])
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inl (by simp [GzWitness.ownedList, h1])
      · exact Or.inl (by simp [GzWitness.ownedList, h1])
    · rw [hposS] at hxP; cases hxP; omega
  obtain ⟨Hpre, Hpost⟩ := HCD _ _ _ hb1 hpre
  refine ⟨Hpre, fun rv mD osD hpo => ?_⟩
  obtain ⟨rd, gw3, nextOut, rfl, W, hnoS', FD⟩ := Hpost rv mD osD hpo gw1 (by rw [hgz]) SS
  rw [hnoS] at hnoS'; cases hnoS'
  obtain ⟨nO, aO, xHv, aO', _, hnO, haO, hxHv, _, hle', hxeq, _, hrdD, hpresD, hposW, hskW, _, _, _, hterm, hbudW,
    hsomeW, _⟩ := W
  rw [hnoS] at hnO; cases hnO
  rw [haoS] at haO; cases haO
  have hg3 : gw3.gzBid = gw1.gzBid := FD.1.2.2.1
  obtain ⟨xh2, hxh2, hlt2, hsx2⟩ := gzrd_haveStruct h FD.1.2.2.2.2.1
  rw [hxHv] at hxh2
  cases hxh2
  have hsD : GzrdSlotOK mD bid := by
    obtain ⟨sblk, hsb, hsr, hsk, hsal, hsin⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbidS : mS.blocks bid = some sblk := (hmutRS1.2.1 bid (Ne.symm hgzbid1)).trans hsb
    have hbbne : bid ≠ bb := fun he => hd (Or.inr (Or.inr (Or.inr he.symm)))
    have := ((FD.1.2.2.2.2.2.2.2.2.2.2.2.1).2 bid sblk hbidS hsk).1 (fun hx => by
      simp only [PtrBlock, Option.some.injEq] at hx; exact hbbne hx.symm)
    exact ⟨sblk, this, hsr, hsk, hsal, hsin⟩
  rw [hg3, hgz] at hsx2
  refine ⟨rd, xHv, _, rfl, hlt2, hsx2, by simp [FieldVals.set], hsD, fun mN m3 hwN hs3 hmut3 => ?_⟩
  -- the stores `n = x.have; x.have = 0;` as a step
  have hm0 : (m0.blocks bid).isNone = true :=
    gzrd_m0_none E.2.1.1 (E.2.2.2.1.abs_clean bid (List.mem_singleton.mpr rfl))
  have hgz3 : gw3.gzBid = gw.gzBid := hg3.trans hgz
  obtain ⟨sblkD, hsbD, hsrD, hskD, hsalD, hsinD⟩ := hsD
  have hmutN : MemMutRange mD mN bid 0 4 := gzrd_mut_of_write ⟨sblkD, hsbD, hsrD, hskD, hsalD, hsinD⟩ hwN
  have PN := gzrd_stepPreC_slotMut ⟨FD.1.1, FD.1.2.2.2.2.1, FD.1.2.2.2.2.2.1, FD.1.2.2.2.2.2.2.1,
    FD.1.2.2.2.2.2.2.2.2.1, FD.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ hm0 hsbD hskD hmutN
  have hgzbid3 : gw3.gzBid ≠ bid := by rw [hgz3]; exact hgzbid
  have hgzN : mN.blocks gw3.gzBid = mD.blocks gw3.gzBid := hmutN.2.1 _ hgzbid3
  have hmut3' : MemMutRange mN m3 gw3.gzBid 0 4 := by rw [hgz3]; exact hmut3
  obtain ⟨gzbN, hgzbN, _⟩ := PN.2.1.2.1
  have effH : OSLocalEffect mN m3 osD osD (gzrdHaveMr gw3.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mN osD _) hmut3' (by rw [hgzbN]; rfl) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have have03 : readNatField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "have" = some 0 := by
    rw [hgz3]; unfold readNatField?
    rw [gzrd_structAt_readField (v := Val.int .u32 (BitVec.ofInt 32 (Int.ofNat 0))) hs3 rfl gzrd_field_x_have
      (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte])]
    rfl
  have hx0 : 0 ≤ x := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, xHave0, xPos0, -, -, -, -, -, -, -, -, -, -, -, f12, f13,
      -, -, -, -, -, -, -, b8, -⟩ := S.2.1
    rw [hx] at f13; cases f13; rw [hND.1] at f12; cases f12; simpa using b8
  have hposD : readIntField? prog.tags mD (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some x := hposW.trans hposS
  have hposN : readIntField? prog.tags mN (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some x := by
    rw [readIntField?_congr_block prog.tags hgzN]; exact hposD
  obtain ⟨B3, mode3, safe3, posE3, _, skE3, eofE3, howE3, avE3⟩ := gzrd_haveZero_baseC h PN.1 PN.2.1 PN.2.2.1
    PN.2.2.2.1 PN.2.2.2.2.2 effH have03 (fun x' hx' => by rw [hposN] at hx'; cases hx'; exact hx0)
  have effC : OSLocalEffect mD m3 osD osD [(bid, 0, 4), (gw3.gzBid, 0, 4)] (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mD osD _) hmutN
      (by rw [hsbD]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)) hmut3' (by rw [hgzbN]; rfl) (.tail _ (.head _))
      (Nat.le_refl _) (Nat.le_refl _)
  have hnown3 : bid ∉ gw3.ownedList := fun hm => by
    obtain ⟨blk2, h1, h2, _⟩ := FD.1.2.2.2.2.1.owned_heap bid hm
    rw [hsbD] at h1; cases h1; rw [hskD] at h2; cases h2
  have hbd3 : ¬ (bid ∈ gw3.ownedList ∨ bid = osD.errnoBlk ∨ osD.strerrorBlk = some bid) := by
    rintro (hm | he | hs)
    · exact hnown3 hm
    · obtain ⟨_, heb, _, _, _, hek⟩ := FD.1.1.2.2.errnoValid
      rw [← he, hsbD] at heb; cases heb; rw [hskD] at hek; cases hek
    · obtain ⟨_, _, _, blk2, h1, h2, _⟩ := FD.1.2.2.2.2.2.2.2.2.1 bid hs
      rw [hsbD] at h1; cases h1; rw [hskD] at h2; cases h2
  have F3 := gzrd_frozenStep_of_gzBufC (bb := bid) FD.1.1 FD.1.2.2.2.2.1 FD.1.2.2.2.2.2.2.1 FD.1.2.2.2.2.2.2.2.2.1
    effC (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl) ⟨sblkD, hsbD, hsrD⟩ hbd3 B3 mode3 safe3
  have hst3 := gzrd_stepPre_of_post F3.1
  have effS : OSLocalEffect mR mS os1 os1 [(gw1.gzBid, 160, 172)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mR os1 _) hmutRS1 (by rw [hgzb]; rfl) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have FS := frozenGzReadStepPost_of_gzOnly S effS (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl)
    SS.2.1 SS.2.2.1 SS.2.2.2.2.2
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bb ∨ b = bid) (fun b hb => by
      rcases hb with ((h1 | h1) | h1) | h1
      · exact h1
      · exact h1.elim
      · simp only [PtrBlock, Option.some.injEq] at h1; exact Or.inl h1.symm
      · exact Or.inr h1)
    (gzrd_frozenStep_trans hown2 (gzrd_frozenStep_trans hown2 (gzrd_frozenStep_trans hown2 hHR.2.1 FS) FD) F3)
  -- facts at `m3`
  have hgzD : mN.blocks gw.gzBid = mD.blocks gw.gzBid := by rw [← hgz3]; exact hgzN
  have hbidbb : bb ≠ bid := fun he => hd (Or.inr (Or.inr (Or.inr he)))
  have hbgz' : bb ≠ gw.gzBid := by rw [← hgz]; exact hbgz
  have hbb3 : m3.blocks bb = mD.blocks bb := (hmut3.2.1 bb hbgz').trans (hmutN.2.1 bb hbidbb)
  have hP_RD : PreservesOutsideRange mR mD bb boffC r.toNat :=
    (PreservesOutsideRange.congr_block rfl hbbS (PreservesOutsideRange.refl mR bb boffC _)).trans (hpresD bb boffC rfl)
  have hsum := hHR.2.2.2.2.2.1
  have hoff := hHR.2.2.2.2.2.2.2.1
  have hrdR := hHR.2.2.2.2.2.2.2.2.1
  have hpresH := hHR.2.2.2.2.2.2.2.2.2.1
  have hkN : (BitVec.ofNat 32 xHv).toNat = xHv := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
  have hxle : xHv ≤ r.toNat := by omega
  have hrd3 : got.toNat + (BitVec.ofNat 32 xHv).toNat = 0 ∨
      Readable m3 (.ptr bb boff) (got.toNat + (BitVec.ofNat 32 xHv).toNat) := by
    rw [hkN]
    exact (gzrd_readable_concat hP_RD hoff hrdR hrdD (by rw [hbbR]; rfl)).imp id (Readable.congr_block hbb3)
  have hpres3 : PreservesOutsideRange m2 m3 bb boff len.toNat :=
    (hpresH.trans (gzrd_preserves_shrink hP_RD (by rw [hoff]; omega) (by rw [hoff]; omega))).trans
      (PreservesOutsideRange.congr_block rfl hbb3 (PreservesOutsideRange.refl mD bb boff _))
  obtain ⟨bblk', hbb', hbsz, _, hbperm, _⟩ := hP_RD.1 bblk hbbR
  have hwr3 : Writable m3 (.ptr bb boffC) lenC.toNat := by
    refine ⟨bb, boffC, bblk', rfl, hbb3.trans hbb', hbperm.trans hbrw, ?_⟩
    unfold Mem.inBounds at hbin ⊢; rw [hbsz]; exact hbin
  have hbSS : (mS.blocks bb).isSome = true := by rw [hbbS, hbbR]; rfl
  have hd3 : ¬ (bb ∈ gw3.ownedList ∨ bb = osD.errnoBlk ∨ osD.strerrorBlk = some bb ∨ bb = bid) := by
    rintro (h1 | h1 | h1 | h1)
    · by_cases h0 : bb ∈ gw1.ownedList
      · exact hd (Or.inl h0)
      · have := FD.1.2.2.2.2.2.2.2.1 bb h1 h0; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbSS; cases hbSS
    · exact hd (Or.inr (Or.inl (h1.trans FD.1.2.1)))
    · rcases FD.1.2.2.2.2.2.2.2.2.2.1 bb h1 with h2 | h2
      · exact hd (Or.inr (Or.inr (Or.inl h2)))
      · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at hbSS; cases hbSS
    · exact hbidbb h1
  obtain ⟨hslN, hrN, -, -⟩ := gzrd_slot_after_write (prog := prog) ⟨sblkD, hsbD, hsrD, hskD, hsalD, hsinD⟩ hwN
  have hbid3 : m3.blocks bid = mN.blocks bid := hmut3.2.1 bid (Ne.symm hgzbid)
  have hsl3 : GzrdSlotOK m3 bid := by
    obtain ⟨b4, hb4, h1, h2, h3, h4⟩ := hslN; exact ⟨b4, hbid3.trans hb4, h1, h2, h3, h4⟩
  have hr3 : Sem.readVal prog.tags m3 bid 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 xHv)) := by
    rw [readVal_eq_of_blocks_eq prog.tags hbid3]; exact hrN
  have hskip3 : readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gz_state" "skip" = some 0 := by
    rw [skE3, readIntField?_congr_block prog.tags hgzN, hskW]
    exact readIntField?_of_field_eq (hG4 "skip" (by decide)) hHR.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpos3 : readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some x := posE3.trans hposN
  have hT3 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m3 gw3 := fun _ =>
    Zlib.Proof.Gzread.gzr_inv_tight_of_bound B3 hpos3 have03 (by omega)
  have hph1 : gzrdReadPhase prog.tags m1 gw.gzBid = 2 := by
    rw [← gzrdReadPhase_congr (hmut.2.1 gw.gzBid hgzbid), ← hgz]
    unfold gzrdReadPhase
    split
    · rename_i hc; exact absurd hc (fun hc => hc.elim (fun h1 => h1 hND.1) hND.2)
    · first | rfl | (split <;> first | rfl | (rename_i h2; exact absurd hhow h2))
  have hph3 : (readIntField? prog.tags mD (.ptr gw3.gzBid 0) "gz_state" "eof" ≠ some 0 ∧
        readNatField? prog.tags mD (.ptr gw3.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      readIntField? prog.tags mD (.ptr gw3.gzBid 0) "gz_state" "how" = some 0 →
      gzrdReadPhase prog.tags m3 gw.gzBid < 2 := by
    intro hc
    rw [← hgz3]
    unfold gzrdReadPhase
    rw [eofE3, howE3, avE3, readIntField?_congr_block prog.tags hgzN, readIntField?_congr_block prog.tags hgzN,
      readNatField?_congr_block prog.tags hgzN]
    rcases hc with hc | hc
    · split
      · omega
      · rename_i hc'; exact absurd (Or.inr hc) hc'
    · split
      · omega
      · split
        · rename_i h2; rw [hc] at h2; cases h2
        · omega
  have hmeasA : strict = true →
      (∀ rb, os1.readBudget = some rb → ∃ rb', osD.readBudget = some rb' ∧ rb' ≤ rb) ∧
      (rd = 0 → (BitVec.ofNat 32 xHv).toNat ≠ 0 ∨
        (∀ rb, os1.readBudget = some rb → ∃ rb', osD.readBudget = some rb' ∧ rb' < rb) ∨
        gzrdReadPhase prog.tags m3 gw.gzBid < gzrdReadPhase prog.tags m1 gw.gzBid) := fun _ => ⟨hbudW, fun he => by
    by_cases hxv : xHv = 0
    · have hr0 : rd.toInt = 0 := by rw [he]; rfl
      right; right
      rw [hph1]
      rcases hterm hr0 hxv with ⟨⟨e', he', hne'⟩, hav⟩ | ⟨hhow0, _⟩
      · exact hph3 (Or.inl ⟨by rw [he']; exact fun hc => hne' (Option.some.inj hc), hav⟩)
      · exact hph3 (Or.inr hhow0)
    · left; rw [hkN]; exact hxv⟩
  have A : GzrdAfterArm strict prog gEnv m0 os0 bb boff len bid m2 os2 gw2 m1 os1 gw.gzBid m3 osD gw3 got lenC boffC
      (BitVec.ofNat 32 xHv) rd :=
    ⟨hst3, FT, fun rb h => by
        obtain ⟨rb', h1, hle1⟩ := hHR.2.2.1 rb h
        obtain ⟨rb'', h2, hle2⟩ := hbudW rb' h1
        exact ⟨rb'', h2, Nat.le_trans hle2 hle1⟩, fun h => hsomeW (hHR.2.2.2.1 h), hT3,
      ⟨x, 0, hpos3, have03, by rw [hkN]; omega, by rw [hkN]; omega, fun _ => by rw [hkN]; omega⟩, hsum,
      by rw [hkN]; omega, hoff, hrd3, hpres3, hwr3, hd3, hsl3, hr3, hskip3, hgz3, hmeasA⟩
  dsimp only
  rw [gzrd_exitBlockR]
  · exact gzrd_read_afterArm h E hn hb1 A
  · rfl
  · rfl

end Zlib.Proof.GzreadRd
