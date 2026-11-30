import Zlib.Proof.Gzread.Look.CopyInv
import Zlib.Proof.Gzread.Look.ResetAt
import Zlib.Proof.Gzread.ErrPost

/-! # `gz_look`: the pre-tied post (return `0`, `how = COPY`) of the raw-copy branch from its
memory relation (`Zlib.Proof.GzreadLookCopyAt`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_mem_msg_cases {gw : GzWitness} {nm : Option BlockId} {b : BlockId}
    (hb : b ∈ ({ gw with msg? := nm } : GzWitness).ownedList) : b ∈ gw.ownedList ∨ nm = some b := by
  rcases gw_mem_set_msg hb with h | h
  · exact Or.inl (gw_mem_of_none (nm := gw.msg?) h)
  · exact Or.inr h

theorem gzr_mem_msg_keep {gw : GzWitness} {nm : Option BlockId} {b : BlockId} (hb : b ∈ gw.ownedList)
    (hm : ∀ mb, gw.msg? = some mb → b ≠ mb) : b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := by
  have hb' : b ∈ ({ gw with msg? := gw.msg? } : GzWitness).ownedList := hb
  rcases gw_mem_set_msg hb' with h | h
  · exact gw_mem_of_none h
  · exact absurd rfl (hm b h)

theorem gzr_b8_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {r : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hh : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0) :
    ∀ x, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → 0 ≤ x + (r : Int) := by
  intro x hx
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    _, _, _, _, _, _, _, _, _, _, _, f12, f13, _, _, _, _, _, _, _, b8, _⟩
  rw [hh] at f12; cases f12
  rw [hx] at f13; cases f13
  omega

theorem gzr_lookAt_of_copy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {mF : Mem} {sz r : Nat} {ob : BlockId} {nm : Option BlockId}
    {mr : List (BlockId × Nat × Nat)}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hout : gw.out? = some ob)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hnd2 : ({ gw with msg? := nm } : GzWitness).ownedList.Nodup)
    (hnmF : ∀ b, nm = some b → b ∉ gw.ownedList →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (E : OSLocalEffect m mF os os mr (fun b => b = ob ∨ (nm = some b ∧ b ∉ gw.ownedList))
      (fun b => b ∈ ({ gw with msg? := nm } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
      (fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := nm } : GzWitness).ownedList))
    (hmr : ∀ b, TouchesBlock mr b → b = gw.gzBid ∨ b = ob) (hgzT : TouchesBlock mr gw.gzBid)
    (hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', mF.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u)
    (hGS : ∀ fld, fld ≠ "x" → fld ≠ "how" → fld ≠ "err" → fld ≠ "msg" → fld ≠ "strm" →
      readField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hposF : readField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos")
    (hnext : readField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hhave : readNatField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "have" = some r)
    (hZS : ∀ fld, fld ≠ "avail_in" →
      readField? prog.tags mF (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hAI : readNatField? prog.tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hhow : readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "how" = some 1)
    (hmsgC : GzrMsgOk prog.tags mF gw.gzBid nm)
    (herr : ∃ e, readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧ ((nm.isSome = true → e ≠ -4) ∧ -5 ≤ e ∧ e ≤ 0))
    (hr : r ≤ sz)
    (hbound : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r : Int) ≤ 2 ^ 63 - 1) :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 0)) mF os := by
  have herrEq := hstep.1.2.2.errnoBlkEq
  have hne_err : ∀ b, b ∈ gw.ownedList → b ≠ os.errnoBlk := fun b hb => by
    rw [herrEq]; exact (hstep.2.2.2.1 b hb).2
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hobmem : ob ∈ gw.ownedList := by simp [GzWitness.ownedList, hout]
  have hgz2 : gw.gzBid ∈ ({ gw with msg? := nm } : GzWitness).ownedList := by simp [GzWitness.ownedList]
  have hnd := hstep.2.1.1
  have htm : ∀ b, TouchesBlock mr b → b ∈ gw.ownedList := fun b ht =>
    (hmr b ht).elim (fun e => e ▸ hgzmem) (fun e => e ▸ hobmem)
  have hheap : ∀ b ∈ gw.ownedList, ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap := fun b hb => by
    obtain ⟨blk, h1, h2, _⟩ := hstep.2.1.owned_heap b hb; exact ⟨blk, h1, h2⟩
  have hmbS : ∀ b, (∃ blk, m.blocks b = some blk) → (b = ob ∨ (nm = some b ∧ b ∉ gw.ownedList)) →
      b ∈ gw.ownedList := fun b ⟨blk, hb⟩ h => h.elim (fun e => e ▸ hobmem) (fun h' => by
    have := (hnmF b h'.1 h'.2).1; rw [hb] at this; cases this)
  have hmemNm : ∀ b, nm = some b → b ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun b hb => by
    rw [hb]; exact (gw_perm_set_msg gw b).mem_iff.mpr (by simp)
  have hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ≠ ob → (∀ mb, gw.msg? = some mb → b ≠ mb) →
      mF.blocks b = m.blocks b := fun b hb hne hno hnm => by
    obtain ⟨blk, hblk, _⟩ := hheap b hb
    exact E.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => (hmr b ht).elim hne hno) (fun hm => hm.elim hno (fun h => h.2 hb))
      (fun hf => hf.2 (gzr_mem_msg_keep hb hnm)) (hne_err b hb) (fun _ => rfl)
  have hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by
      obtain ⟨blk', h1, h2, _⟩ := E.2.2.2.2.2.1 gw.gzBid blk hb (hne_err _ hgzmem) (Or.inl hgzT)
        (fun hf => hf.2 hgz2) (fun _ => rfl)
      exact ⟨blk', h1, h2⟩
  have hnotown : ∀ b, m.blocks b = none → b ∉ gw.ownedList := fun b hb hm => by
    obtain ⟨blk, h1, _⟩ := hheap b hm; rw [hb] at h1; cases h1
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → mF.blocks b = m.blocks b := by
    intro b blk hb hk hp
    have hno : b ∉ gw.ownedList := fun hm => by
      obtain ⟨blk', h1, h2⟩ := hheap b hm; rw [hb] at h1; cases h1; rw [hk] at h2; cases h2
    have hne : b ≠ os.errnoBlk := fun he => by
      obtain ⟨eb, he1, _, _, hep, _⟩ := hstep.1.2.2.errnoValid
      rw [← he, hb] at he1; cases he1; rw [hp] at hep; cases hep
    exact E.2.2.2.2.1 b (by rw [hb]; rfl) (fun ht => hno (htm b ht)) (fun hm => hno (hmbS b ⟨blk, hb⟩ hm))
      (fun hf => hno hf.1) hne (fun _ => rfl)
  have hb8 := gzr_b8_of_inv (r := r) hstep.2.1 hhave0
  have hinvF : ∀ tP, GzStateInvBase tP true true prog.tags gEnv mF { gw with msg? := nm } := fun tP =>
    gzr_inv_after_copy hstep.2.1 hszF hpos hstep.2.2.1 hout hnd2 hkeep hgzm hobm hroG hGS hposF hnext hhave hb8 hZS
      (Or.inr ⟨hhow, hAI⟩) hmsgC herr hr hbound
  have hmodeF : readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide) (by decide) (by decide)) hstep.2.2.1
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hstep.2.2.2.1 b hb).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hszF' : readNatField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "size" = some sz :=
    readNatField?_of_field_eq (hGS "size" (by decide) (by decide) (by decide) (by decide) (by decide)) hszF
  have F : FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) mF os
      ({ gw with msg? := nm } : GzWitness) := by
    refine ⟨⟨OSLocalEffect.to_libGlobalsOk hstep.1 E (fun b hm0 _ => ⟨fun ht => hgzm0 b hm0 (htm b ht),
        fun hm => hm.elim (fun he => hgzm0 b hm0 (he ▸ hobmem)) (fun h => by
          have := (hnmF b h.1 h.2).2.1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
        fun hf => hgzm0 b hm0 hf.1, fun _ => rfl⟩) (fun _ => rfl),
      rfl, rfl, rfl, hinvF false, hmodeF, fun b hb => ?_, fun b hb hn => ?_,
      fun b hs => ?_, fun b hs => Or.inl hs, ?_, ?_, OSLocalEffect.to_noHeapLeak E (fun b h => h.1), ?_⟩,
      _, _, E, fun b hb => ?_⟩
    · rcases gzr_mem_msg_cases hb with h1 | h1
      · exact hstep.2.2.2.1 b h1
      · by_cases hbo : b ∈ gw.ownedList
        · exact hstep.2.2.2.1 b hbo
        · exact ⟨(hnmF b h1 hbo).2.1, (hnmF b h1 hbo).2.2⟩
    · rcases gzr_mem_msg_cases hb with h1 | h1
      · exact absurd h1 hn
      · exact (hnmF b h1 hn).1
    · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
      have hS : mF.blocks b = m.blocks b := E.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => h1 (htm b ht))
        (fun hm => h1 (hmbS b ⟨blk, hblk⟩ hm)) (fun hf => h1 hf.1) h3 (fun _ => rfl)
      refine ⟨fun h' => ?_, h2, h3, blk, hS.trans hblk, hk, hpm⟩
      rcases gzr_mem_msg_cases h' with h4 | h4
      · exact h1 h4
      · have := (hnmF b h4 h1).1; rw [hblk] at this; cases this
    · refine OSLocalEffect.to_framePreserved E (fun b _ hna => ⟨fun ht => hna (Or.inl (htm b ht)),
        fun hm => hm.elim (fun he => hna (Or.inl (he ▸ hobmem))) (fun h => hna (Or.inr (Or.inl (hmemNm b h.1)))),
        fun hf => hna (Or.inl hf.1),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => rfl⟩) (fun b _ hna ha => hna (Or.inr (Or.inl ha.1)))
    · refine OSLocalEffect.to_stackPostPreserved_lib hstep.1 E rfl (fun b blk hb hk => ⟨fun ht => ?_, fun he => ?_⟩)
      · obtain ⟨g, hg, hgk⟩ := hheap b (htm b ht)
        rw [hg] at hb; injection hb with hb; subst hb; rw [hgk] at hk; cases hk
      · obtain ⟨g, hg, hgk⟩ := hheap b (hmbS b ⟨blk, hb⟩ he)
        rw [hg] at hb; injection hb with hb; subst hb; rw [hgk] at hk; cases hk
    · intro size hs hp hmd old ho mb hmb
      refine hstep.2.2.2.2.2 size ?_ hp ?_ old ho mb ?_
      · exact readNatField?_of_field_eq (hGS "size" (by decide) (by decide) (by decide) (by decide) (by decide)).symm hs
      · exact readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide) (by decide) (by decide)).symm hmd
      · rw [← hZS "msg" (by decide)]; exact hmb
    · rcases hb with ht | he
      · exact Or.inl (htm b ht)
      · exact he.elim (fun e => Or.inl (e ▸ hobmem)) (fun h => Or.inr (Or.inl (hmemNm b h.1)))
  refine ⟨gw, BitVec.ofInt 32 0, { gw with msg? := nm }, rfl, rfl, hstep, Or.inl (by decide),
    fun _ => hinvF true, by unfold readIntField?; rw [hposF],
    by unfold readIntField?; rw [hGS "skip" (by decide) (by decide) (by decide) (by decide) (by decide)],
    fun _ h1 => absurd h1 (by decide), fun _ _ hh => absurd (hh.symm.trans hhow) (by decide),
    fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, F, fun _ => ⟨sz, 1, hszF', gzr_size_ge8 hstep.2.1 hszF hpos, hhow,
      Or.inr (Or.inl rfl), fun h2 => absurd h2 (by decide), fun _ => hAI⟩, fun h1 => absurd h1 (by decide),
      Or.inl (gzr_natField_eq (hGS "size" (by decide) (by decide) (by decide) (by decide) (by decide)))⟩

end Zlib.Proof.Gzread
