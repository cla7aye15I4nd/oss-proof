import Zlib.Proof.Deflate.Main.Gz.Adler

/-!
# `deflate()` gzip states — the `strm->adler = crc32…` step and `DMStep` transitivity (`Zlib.Proof.DeflateMainGzStepA`)

* `dmg_zs_rf`: stream fields other than `adler` survive a write of bytes `96..104` of the stream struct.
* `dmg_step_adl`: a call with a read-only extension followed by the `adler` write is a `DMStep`.
* `dmg_step_trans`: `DMStep` composes.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmg_zs_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {blk : Block}
    (hmut : MemMutRange mc m3 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104)) (hstc : mc.blocks sb = some blk)
    (hne : sb ≠ os.errnoBlk) (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63) :
    ∀ fld, fld ≠ "adler" → readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mc (.ptr sb soff) "z_stream_s" fld := by
  have hok := zStreamLayoutOK_of_init h
  have hcomp := zStreamSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "adler") (s := zStreamSchema)
      (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : zStreamSchema.size = 112 := rfl
    subst hoff hty
    have hO : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt = soff.toInt + fd.off :=
      int64_ofInt_toInt (by omega) (by rw [hsize] at hlt; omega)
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (by rw [hO]; omega) ?_
    rw [hO, hsz]
    dsimp only at hdisj
    rw [hsize] at hlt
    omega

theorem dmg_step_adl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mA m7 mC : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {sblk : Block}
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hsb : mA.blocks sb = some sblk) (hsbp : sblk.perm = .rw) (hne : sb ≠ os.errnoBlk)
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hro : ROExt mA m7) (hmut : MemMutRange m7 mC sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104))
    (hlibC : LibGlobalsOk prog gEnv m0 os0 mC os) (hinvC : DeflateStateInv prog.tags gEnv mC (.ptr sb soff) dw)
    (hadl : ∃ c, readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "adler" = some c)
    (hslA : DeflateRestSlack prog.tags mA dw) {nO : Val} {aO : Nat}
    (s_no : readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (s_ao : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO) :
    DMStep prog gEnv m0 os0 mA mC os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  have hlt : ∀ b, (mA.blocks b).isSome = true → b < mA.nextBlock := fun b hb => by
    cases hm : mA.blocks b with
    | none => simp [hm] at hb
    | some _ => exact lt_nextBlock_of_some hm
  have h7 : ∀ b, (mA.blocks b).isSome = true → m7.blocks b = mA.blocks b := fun b hb => hro.2.1 b (hlt b hb)
  have hsb7 : m7.blocks sb = some sblk := (h7 sb (by simp [hsb])).trans hsb
  have hT := dmg_zs_rf h hmut hsb7 hne hs0 hs1
  have hZ : ∀ fld, fld ≠ "adler" → readField? prog.tags mC (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld hf =>
    (hT fld hf).trans (readField?_congr_block _ (h7 sb (by simp [hsb])))
  have hZN : ∀ fld, fld ≠ "adler" → readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun fld hf => by unfold readNatField?; rw [hZ fld hf]
  have hOth : ∀ b, b ≠ sb → (mA.blocks b).isSome = true → mC.blocks b = mA.blocks b :=
    fun b hb hs => (hmut.2.1 b hb).trans (h7 b hs)
  obtain ⟨stblk, hstb, _⟩ := hinvA.owned_heap _ hstO
  have hSt : mC.blocks dw.stBid = mA.blocks dw.stBid := hOth _ (Ne.symm hsbst) (by simp [hstb])
  have hfp : FramePreserved mA mC (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    refine ⟨fun b hs hna => hOth b (fun e => hna (Or.inl e)) hs, fun b blk hn hs hna => ?_⟩
    have hbne : b ≠ sb := fun e => hna (Or.inl e)
    by_cases hlt' : b < mA.nextBlock
    · rw [hmut.2.1 b hbne, hro.2.1 b hlt', hn] at hs; cases hs
    · exact hro.2.2 b blk (Nat.le_of_not_lt hlt') (by rw [← hmut.2.1 b hbne]; exact hs)
  have hle := LocalEffect.trans_noAlloc (mr := [(sb, soff.toInt.toNat + 96, soff.toInt.toNat + 104)])
    (S := fun _ => False) (LocalEffect.of_roExt (os := os) hro)
    (LocalEffect.of_memMutRange (os := os) hmut (by simp [hsb7]))
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ _ h => h) (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h) (fun _ h => h)
  refine ⟨hlibC, hinvC, fun hacc => ?_, hZ "msg" (by decide), hZ "next_in" (by decide), hZ "avail_in" (by decide),
    readField?_congr_block _ hSt, fun w hw hw0 => ⟨w, by rw [readIntField?_congr_block _ hSt]; exact hw, hw0⟩,
    fun b blk hb hp => ?_, nO, nO, aO, aO, s_no, s_ao, (hZ _ (by decide)).trans s_no, (hZN _ (by decide)).trans s_ao,
    Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), ?_, ?_, localEffect_tighten_gen hle hfp,
    DeflateRestSlack.congr_block hSt hslA,
    fun he => he.congr (hOth _ (Ne.symm hne) (by obtain ⟨b, hb, _⟩ := he; simp [hb]))⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, ⟨d, hd⟩⟩ := hacc
    exact ⟨⟨a, (hZN _ (by decide)).trans ha⟩, ⟨b, (hZN _ (by decide)).trans hb⟩, hadl,
      ⟨d, by unfold readIntField? at hd ⊢; rw [hZ _ (by decide)]; exact hd⟩⟩
  · have hbne : b ≠ sb := fun e => by subst e; rw [hsb] at hb; cases hb; rw [hsbp] at hp; cases hp
    rw [hOth b hbne (by simp [hb])]; exact hb
  · refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩ <;> rw [hsb] at hb <;> cases hb <;>
      obtain ⟨blk', hb', hm, hby⟩ := hmut.2.2 _ hsb7
    · exact ⟨blk', hb', hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    · exact ⟨blk', hb', fun i hi => hby i (by omega)⟩
  · refine ⟨Nat.le_trans hro.1 hmut.1, fun b blk hb hk => ⟨fun hn => ?_, ?_⟩⟩
    · rw [hOth b (fun e => hn (Or.inl e)) (by simp [hb])]; exact hb
    · by_cases hbs : b = sb
      · subst hbs; rw [hsb] at hb; cases hb
        obtain ⟨blk', hb', hm, _⟩ := hmut.2.2 _ hsb7
        exact ⟨blk', hb', hm.2.2.2.1.trans hk⟩
      · exact ⟨blk, (hOth b hbs (by simp [hb])).trans hb, hk⟩

theorem dmg_step_trans {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB mC : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hwrA : ∀ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mA nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (h1 : DMStep prog gEnv m0 os0 mA mB os sb soff dw) (h2 : DMStep prog gEnv m0 os0 mB mC os sb soff dw) :
    DMStep prog gEnv m0 os0 mA mC os sb soff dw := by
  obtain ⟨_, _, hacc1, hmsg1, hni1, hai1, hgz1, hwr1, hro1, nO, nO1, aO, aO1, s_no, s_ao, s_no1, s_ao1, haO1, hnoEq,
    hnoLt, hpres1, hspp1, heff1, _, hE1⟩ := h1
  obtain ⟨hlib2, hinv2, hacc2, hmsg2, hni2, hai2, hgz2, hwr2, hro2, nO1', nO2, aO1', aO2, t_no1, t_ao1, t_no2,
    t_ao2, haO2, hnoEq2, hnoLt2, hpres2, hspp2, heff2, hslk2, hE2⟩ := h2
  have f1 : nO1 = nO1' := Option.some.inj (s_no1.symm.trans t_no1)
  have f2 : aO1 = aO1' := Option.some.inj (s_ao1.symm.trans t_ao1)
  subst f1 f2
  by_cases hz : aO = 0
  · -- no output at all
    have e1 : aO1 = 0 := by omega
    have e2 : aO2 = 0 := by omega
    subst hz e1 e2
    refine ⟨hlib2, hinv2, fun h => hacc2 (hacc1 h), hmsg2.trans hmsg1, hni2.trans hni1, hai2.trans hai1,
      hgz2.trans hgz1, fun w hw hw0 => ?_, fun b blk hb hp => hro2 b blk (hro1 b blk hb hp) hp,
      nO, nO2, 0, 0, s_no, s_ao, t_no2, t_ao2, Nat.le_refl _, fun _ => (hnoEq2 rfl).trans (hnoEq rfl),
      fun h => absurd h (Nat.lt_irrefl _),
      hpres1.trans hpres2, stackPost_trans_bl hspp1 hspp2 (fun b hb => hb)
        (fun b hb => hb.imp id (fun h => absurd h.1 (Nat.lt_irrefl _))),
      LocalEffect.trans_noAlloc heff1 heff2 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
        (fun b hb => hb) (fun b hb => hb.imp id (Or.imp id (fun h => absurd h.1 (Nat.lt_irrefl _)))), hslk2,
      fun h => hE2 (hE1 h)⟩
    obtain ⟨w1, hw1, hw10⟩ := hwr1 w hw hw0
    exact hwr2 w1 hw1 hw10
  obtain ⟨⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩, hdisjO⟩ := hwrA nO aO s_no s_ao hz
  subst hnOeq
  have hob_n := hdisjO ob rfl
  have hobO : ob ∉ dw.ownedList := fun h => hob_n (Or.inl h)
  have hobS : ob ≠ sb := fun h => hob_n (Or.inr h)
  obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
  have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
  have hnO1blk : ∀ b, PtrBlock nO1 = some b → b = ob := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoEq h10] at hb; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
    · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoLt (by omega)
      rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb
      simp only [Val.ptr.injEq] at g1
      rw [← hb]; exact g1.1.symm
  have hob_isS : (mA.blocks ob).isSome = true := by simp [hob]
  have hm1ob_of : aO1 = aO → mB.blocks ob = mA.blocks ob := fun h10 =>
    heff1.2.2.1 ob hob_isS (touchesBlock_nil _) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hobS h
      · exact hobO h
      · omega) id
  have hm2ob_of : aO2 = aO1 → (mB.blocks ob).isSome = true → mC.blocks ob = mB.blocks ob := fun h21 hs =>
    heff2.2.2.1 ob hs (touchesBlock_nil _) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hobS h
      · exact hobO h
      · omega) id
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO ∧ PtrBlock (.ptr ob ooff) = some b)
  have hs1 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO1 < aO ∧ PtrBlock (.ptr ob ooff) = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have hs2 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO1 ∧ PtrBlock nO1 = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [hnO1blk b h2]; rfl
  refine ⟨hlib2, hinv2, fun h => hacc2 (hacc1 h), hmsg2.trans hmsg1, hni2.trans hni1, hai2.trans hai1,
    hgz2.trans hgz1, fun w hw hw0 => ?_, fun b blk hb hp => hro2 b blk (hro1 b blk hb hp) hp,
    .ptr ob ooff, nO2, aO, aO2, s_no, s_ao, t_no2, t_ao2, by omega,
    fun h => (hnoEq2 (by omega)).trans (hnoEq (by omega)), fun h => ?_, hpres1.trans hpres2,
    stackPost_trans_bl hspp1 hspp2 (fun b hb => ?_) (fun b hb => ?_),
    LocalEffect.trans_noAlloc heff1 heff2 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) hs1 hs2,
    hslk2, fun h => hE2 (hE1 h)⟩
  · obtain ⟨w1, hw1, hw10⟩ := hwr1 w hw hw0
    exact hwr2 w1 hw1 hw10
  · have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO →
        (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d :=
      fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    by_cases h10 : aO1 = aO
    · have hnO1' : nO1 = .ptr ob ooff := hnoEq h10
      subst hnO1'
      obtain ⟨ob2, ooff2, g1, g2, g3, g4, g5⟩ := hnoLt2 (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ob, ooff, rfl, by rw [g2, h10], by rw [h10] at g3; exact g3, ?_, g5⟩
      exact (PreservesOutsideRange.of_blocks_eq (hm1ob_of h10)).trans (h10 ▸ g4)
    · obtain ⟨ob1, ooff1, g1, g2, g3, g4, g5⟩ := hnoLt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      by_cases h21 : aO2 = aO1
      · have hs1' : (mB.blocks ob).isSome = true := by
          obtain ⟨blk1, hb1, _⟩ := g4.1 oblk hob; simp [hb1]
        have hm2ob := hm2ob_of h21 hs1'
        refine ⟨ob, ooff, rfl, by rw [hnoEq2 h21, g2, h21], ?_, ?_, ?_⟩
        · rw [h21]; exact readable_congr_dr (fun b hb => by cases hb; exact hm2ob) g3
        · exact g4.trans (PreservesOutsideRange.of_blocks_eq hm2ob)
        · rcases g5 with h0 | hw
          · exact Or.inl (by omega)
          · right; rw [hnoEq2 h21, h21]
            exact writable_congr_dr (fun b hb => by rw [g2] at hb; cases hb; exact hm2ob) hw
      · obtain ⟨ob2, ooff2, k1, k2, k3, k4, k5⟩ := hnoLt2 (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rw [g2] at k3
        have hR1 := hRO ((aO : Int) - (aO1 : Int)) (by omega) (by omega)
        refine ⟨ob, ooff, rfl, ?_, ?_, ?_, k5⟩
        · rw [k2, hR1]; congr 2; omega
        · have hr1 : Readable mC (.ptr ob ooff) (aO - aO1) :=
            readable_of_pres_bl g3 k4 (by rw [hR1]; omega)
          have k3' : Readable mC (.ptr ob (Int64.ofInt (ooff.toInt + ((aO - aO1 : Nat) : Int)))) (aO1 - aO2) := by
            rw [show ((aO - aO1 : Nat) : Int) = (aO : Int) - (aO1 : Int) by omega]; exact k3
          have := readable_concat_bl hr1 k3'
          rwa [show aO - aO1 + (aO1 - aO2) = aO - aO2 by omega] at this
        · exact g4.trans (pres_widen_bl k4 (by rw [hR1]; omega) (by rw [hR1]; omega))
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hnO1blk _ h2]; rfl

theorem dmg_step_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {sblk : Block} {nO : Val} {aO : Nat}
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hsb : mA.blocks sb = some sblk)
    (s_no : readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (s_ao : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) : DMStep prog gEnv m0 os0 mA mB os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hS : mB.blocks sb = mA.blocks sb :=
    dmt_local_blk hl (by simp [hsb]) (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))
  refine ⟨hl.1, hl.2.1, StreamAccumulatorsInit.congr_block hS, readField?_congr_block _ hS,
    readField?_congr_block _ hS, readField?_congr_block _ hS, hl.2.2.2.1, hl.2.2.2.2.1,
    fun b blk hb hp => dmt_local_ro hl hinvA hb hp, nO, nO, aO, aO, s_no, s_ao,
    by rw [readField?_congr_block _ hS]; exact s_no, by rw [readNatField?_congr_block _ hS]; exact s_ao,
    Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), PreservesOutsideRange.of_blocks_eq hS,
    ⟨hl.2.2.2.2.2.2.1, fun b blk hb hk => ⟨fun _ => (hl.2.2.2.2.2.2.2 b blk hb hk).1 id,
      (hl.2.2.2.2.2.2.2 b blk hb hk).2⟩⟩,
    hl.2.2.2.2.2.1.mono (fun _ _ h => h) (fun _ h => h)
      (fun b hb => Or.inr (Or.inl (hb.elim (fun e => e ▸ hstO) (fun e => e ▸ hpbO)))) (fun _ h => h),
    hl.2.2.1, DeflateMainTrl.dmLocal_errno hl⟩

end Zlib.Proof.DeflateMainGz
