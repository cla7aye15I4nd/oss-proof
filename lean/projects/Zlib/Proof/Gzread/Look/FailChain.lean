import Zlib.Proof.Gzread.Look.FailRel
import Zlib.Proof.Gzread.Look.InitFailMem

/-! # `gz_look`, failed `inflateInit2`: `GzrLookFailRel` from the program points of the failure path
(`Zlib.Proof.GzreadLookFailChain`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_bme_trans {a b c : Block} (h1 : BlockMetaEq a b) (h2 : BlockMetaEq b c) : BlockMetaEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem gzr_failRel_of_chain {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} {gblk : Block} {vals0 : FieldVals} {w : BitVec 32}
    {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState} {m5 : Mem}
    {hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit} {vb : BlockId} {hle : m5.nextBlock ≤ vb} {base : UInt64}
    {r : BitVec 32} {m' : Mem} {os' : OSState} {rv1' rv2' : Val} {m1 m2 m3 : Mem} {os1 os2 : OSState} {vals3 : FieldVals}
    (hgzb : m.blocks gz = some gblk) (hne : gz ≠ os.errnoBlk)
    (hav0 : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0)
    (hA : GzLookAfterAlloc prog.tags m os gz vals0 w rv1 rv2 m4 os4)
    (hS : GzLookAfterStores prog.tags m4 gz ((vals0.set "in" rv1).set "out" rv2) w m5)
    (hpo : FrozenInflateInit2Post prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
      (gzLookInit2Args prog gz vb) (.int .i32 r) m' os') (hr : r.toInt ≠ 0)
    (hW : readField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" =
      readField? prog.tags (gzLookVerMem m5 hsz vb hle base) (.ptr gz 136) "z_stream_s" "avail_in")
    (hp1 : FreePost m' os' [rv2] rv1' m1 os1) (hp2 : FreePost m1 os1 [rv1] rv2' m2 os2)
    (h3 : StructAt prog.tags m3 gz 0 gzStateSchema true vals3)
    (hv3 : vals3 "size" = some (.int .u32 (BitVec.ofInt 32 0))) (h4 : MemMutRange m2 m3 gz 40 44) :
    GzrLookFailRel prog.tags m os gz m3 os2 := by
  obtain ⟨hos4, hnb4, _, hkeep4, hf1, hf2, _, hnew4, hgz4, _⟩ := hA
  obtain ⟨mS, _, hr1, hr2, hz5⟩ := hS
  obtain ⟨hro, _⟩ := gzL_verStr_alloc (base := base) hle hsz
  obtain ⟨⟨hos', _, strmPtr, wb, streamSz, verPtr, r', hargs, hret, hspp, hcase⟩,
    sp, mr, mb, al, hhead, LE, hmod, _⟩ := hpo.1
  simp only [gzLookInit2Args, List.cons.injEq] at hargs
  obtain ⟨hstrm, _, _, _⟩ := hargs
  subst hstrm
  cases hret
  simp only [List.head?, Option.some.injEq] at hhead
  subst hhead
  rcases hcase with ⟨h0, _⟩ | ⟨_, hpres, _, hnl⟩
  · exact absurd h0 hr
  have hpres' := hpres gz _ rfl
  have hPB : ∀ b, (TouchesBlock mr b ∨ mb b) → b = gz := fun b hb => by
    have := hmod b hb; simp [PtrBlock] at this; exact this.symm
  -- freshness of the two buffers
  have hfreshB : ∀ {rv : Val} {n : Nat} {b : BlockId}, GzFreshHeap m m4 rv n → rv = .ptr b 0 → m.blocks b = none := by
    intro rv n b hf hrv
    rcases hf with h0 | ⟨b', _, hr', hn, _⟩
    · rw [hrv] at h0; cases h0
    · rw [hrv] at hr'; cases hr'; exact hn
  have hkeepF : ∀ x, (m.blocks x).isSome = true → m2.blocks x = m'.blocks x := by
    intro x hx
    have k1 : m1.blocks x = m'.blocks x := by
      refine gzL_freePost_keep hp1 ?_
      rcases gzL_freshHeap_shape hf2 with h0 | ⟨b, hb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, hb, fun he => by subst he; rw [hfreshB hf2 hb] at hx; cases hx⟩
    refine (gzL_freePost_keep hp2 ?_).trans k1
    rcases gzL_freshHeap_shape hf1 with h0 | ⟨b, hb⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, hb, fun he => by subst he; rw [hfreshB hf1 hb] at hx; cases hx⟩
  have hK : ∀ b, b ≠ gz → (m.blocks b).isSome = true → m3.blocks b = m.blocks b := by
    intro b hb hs
    have e4 := hkeep4 b hb hs
    have e5 : m5.blocks b = m.blocks b := (hr2.2.1 b hb).trans ((hr1.2.1 b hb).trans e4)
    rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
    have eV : (gzLookVerMem m5 hsz vb hle base).blocks b = m.blocks b :=
      (hro.2.1 b (lt_nextBlock_of_some (e5.trans hblk))).trans e5
    have e' : m'.blocks b = m.blocks b :=
      (LE.2.2.1 b (by rw [eV, hblk]; rfl) (fun ht => hb (hPB b (Or.inl ht))) (fun hm => hb (hPB b (Or.inr hm)))
        id).trans eV
    rw [h4.2.1 b hb, hkeepF b hs, e']
  -- the `gz_state` block
  obtain ⟨g4, hg4, mt4, by4⟩ := hgz4 gblk hgzb
  obtain ⟨gS, hgS, mtS, byS⟩ := hr1.2.2 g4 hg4
  obtain ⟨g5, hg5, mt5, by5⟩ := hr2.2.2 gS hgS
  have eV : (gzLookVerMem m5 hsz vb hle base).blocks gz = some g5 :=
    (hro.2.1 gz (lt_nextBlock_of_some hg5)).trans hg5
  obtain ⟨g', hg', by'⟩ := hpres'.2 g5 eV
  obtain ⟨g'', hg'', a1, a2, a3, a4, a5⟩ := hpres'.1 g5 eV
  rw [hg'] at hg''; cases hg''
  have hs' : (m.blocks gz).isSome = true := by rw [hgzb]; rfl
  have e2 : m2.blocks gz = some g' := (hkeepF gz hs').trans hg'
  obtain ⟨g3, hg3, mt3, by3⟩ := h4.2.2 g' e2
  have hGZ : BlockMetaEq gblk g3 ∧ ∀ i, ¬ InMutRanges (gzrFailRanges gz) gz i → g3.bytes i = gblk.bytes i := by
    have hoff : (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))).toInt = 136 := by decide
    refine ⟨gzr_bme_trans mt4 (gzr_bme_trans mtS (gzr_bme_trans mt5 (gzr_bme_trans ⟨a1, a2, a3, a4, a5⟩ mt3))),
      fun i hi => ?_⟩
    have hi' : ¬ ((40 ≤ i ∧ i < 44) ∨ (48 ≤ i ∧ i < 64) ∨ (136 ≤ i ∧ i < 248)) := fun hc => hi (by
      rcases hc with hc | hc | hc
      · exact ⟨(gz, 40, 44), by simp, rfl, hc⟩
      · exact ⟨(gz, 48, 64), by simp, rfl, hc⟩
      · exact ⟨(gz, 136, 248), by simp, rfl, hc⟩)
    rw [by3 i (by omega), by' i (by rw [hoff]; omega), by5 i (by omega), byS i (by omega), by4 i (by omega)]
  have hos2 : os2 = os := hp2.2.1.trans (hp1.2.1.trans (hos'.trans hos4))
  subst hos2
  have hnb : m.nextBlock ≤ m3.nextBlock :=
    Nat.le_trans hnb4 (Nat.le_trans hr1.1 (Nat.le_trans hr2.1 (Nat.le_trans hro.1 (Nat.le_trans LE.1
      (Nat.le_trans hp1.2.2.1 (Nat.le_trans hp2.2.2.1 h4.1))))))
  have hTb : ∀ b, TouchesBlock (gzrFailRanges gz) b → b = gz := by
    rintro b ⟨r, hr, hrb⟩
    simp only [gzrFailRanges, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hrb.symm
  refine ⟨rfl, ⟨hnb, rfl, id, Or.inl rfl, fun b hs hnt _ _ _ _ => hK b (fun he => hnt (by
      subst he; exact ⟨(b, 40, 44), by simp, rfl⟩)) hs, fun b blk hb _ ht _ _ => ?_,
    fun eblk he _ _ => ⟨eblk, (hK _ (Ne.symm hne) (by rw [he]; rfl)).trans he, BlockMetaEq.refl _, fun hc _ _ => hc⟩,
    fun _ hf => hf.elim, fun b blk hb h3n => ?_, fun b blk hbn hb3 => ?_⟩, ?_, ?_⟩
  · rcases ht with ht | ht
    · have := hTb b ht; subst this; rw [hgzb] at hb; cases hb
      exact ⟨g3, hg3, hGZ.1, fun _ => hGZ.2⟩
    · exact ht.elim
  · by_cases hbg : b = gz
    · subst hbg; rw [hg3] at h3n; cases h3n
    · rw [hK b hbg (by rw [hb]; rfl), hb] at h3n; cases h3n
  · -- new blocks in `m3`
    have hbg : b ≠ gz := fun he => by subst he; rw [hgzb] at hbn; cases hbn
    have hn1 : ∀ x, rv1 = .ptr x 0 → x ≠ b := fun x hx he => by
      subst he; rw [h4.2.1 x hbg, (hp2.2.2.2.2 x (by rw [hx])).1] at hb3; cases hb3
    have e2 : m2.blocks b = some blk := (h4.2.1 b hbg).symm.trans hb3
    have e1 : m1.blocks b = some blk := by
      rcases gzL_freshHeap_shape hf1 with h0 | ⟨x, hx⟩
      · rw [← e2]; subst h0; exact (hp2.2.2.2.1 rfl b).symm
      · rw [← e2]; exact ((hp2.2.2.2.2 x (by rw [hx])).2 b (Ne.symm (hn1 x hx))).symm
    have hn2 : ∀ x, rv2 = .ptr x 0 → x ≠ b := fun x hx he => by
      subst he; rw [(hp1.2.2.2.2 x (by rw [hx])).1] at e1; cases e1
    have e' : m'.blocks b = some blk := by
      rcases gzL_freshHeap_shape hf2 with h0 | ⟨x, hx⟩
      · rw [← e1]; subst h0; exact (hp1.2.2.2.1 rfl b).symm
      · rw [← e1]; exact ((hp1.2.2.2.2 x (by rw [hx])).2 b (Ne.symm (hn2 x hx))).symm
    have hlt3 : b < m3.nextBlock := lt_nextBlock_of_some hb3
    cases hV : (gzLookVerMem m5 hsz vb hle base).blocks b with
    | none =>
      obtain ⟨c1, _, c3⟩ := LE.2.2.2.2.2 b blk hV e'
      refine ⟨Nat.le_trans hnb4 (Nat.le_trans hr1.1 (Nat.le_trans hr2.1 (Nat.le_trans hro.1 c1))), hlt3, ?_⟩
      rcases c3 with c3 | ⟨_, hk, _⟩
      · exact Or.inl c3
      · rcases hnl b blk e' hk with hc | hc
        · rw [hV] at hc; cases hc
        · exact hc.elim
    | some blkV =>
      have hsV : ((gzLookVerMem m5 hsz vb hle base).blocks b).isSome = true := by rw [hV]; rfl
      have eV' : m'.blocks b = (gzLookVerMem m5 hsz vb hle base).blocks b :=
        LE.2.2.1 b hsV (fun ht => hbg (hPB b (Or.inl ht))) (fun hm => hbg (hPB b (Or.inr hm))) id
      rw [e', hV] at eV'; cases eV'
      by_cases hge : m5.nextBlock ≤ b
      · exact ⟨Nat.le_trans hnb4 (Nat.le_trans hr1.1 (Nat.le_trans hr2.1 hge)), hlt3, Or.inl (hro.2.2 b blk hge hV)⟩
      · exfalso
        have e5 : m5.blocks b = some blk := (hro.2.1 b (Nat.lt_of_not_le hge)).symm.trans hV
        have e4 : m4.blocks b = some blk := ((hr1.2.1 b hbg).symm.trans ((hr2.2.1 b hbg).symm.trans e5))
        rcases hnew4 b hbn (by rw [e4]; rfl) with hx | hx
        · exact hn1 b hx rfl
        · exact hn2 b hx rfl
  · have := gzL_structAt_readField? h3 rfl (by gz_schema_field_tac) hv3
    simp [readNatField?, this]
  · -- `avail_in`
    have E3 : OSLocalEffect m2 m3 os2 os2 [(gz, 40, 44)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.step_range_mem ((OSLocalEffect.refl m2 os2).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
        (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) h4 (by simp [e2]) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)
    have b3 : readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "avail_in" =
        readField? prog.tags m2 (.ptr gz 136) "z_stream_s" "avail_in" :=
      gzr_readField_presR E3 e2 hne id (fun _ => rfl) rfl (zStreamSchemaComplete_of_init h)
        (zStreamLayoutOK_of_init h) (off := 136) (base := 136) rfl (by decide)
        (fun fd _ _ r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    rw [b3, readField?_congr_block prog.tags (hkeepF gz hs'), hW,
      readField?_congr_block prog.tags (hro.2.1 gz (lt_nextBlock_of_some hg5)),
      gzL_structAt_readField? (v := .int .u32 (BitVec.ofInt 32 0)) hz5 rfl (by gz_schema_field_tac) (by simp [FieldVals.set]),
      gzL_readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hav0]
    decide

end Zlib.Proof.Gzread
