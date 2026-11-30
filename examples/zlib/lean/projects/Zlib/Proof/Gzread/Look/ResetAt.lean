import Zlib.Proof.Gzread.Look.ResetInv
import Zlib.Proof.Gzread.PostsCoh
import Zlib.Proof.Gzread.Avail.Trans

/-! # `gz_look`: the pre-tied post after `inflateReset; how = GZIP; junk = …; direct = 0; return 0;`
from the memory relation of that segment (`Zlib.Proof.GzreadLookResetAt`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Memory relation from a state with witness `gw` to the state after the reset tail. -/
def GzrResetRel (tags : TypeEnv) (gEnv : Env) (m : Mem) (os : OSState) (gw : GzWitness) (iw iw' : InflateWitness)
    (m4 : Mem) (os4 : OSState) : Prop :=
  os4 = os ∧ gw.stream? = some (.inl iw) ∧ iw'.stBid = iw.stBid ∧ (iw'.win? = iw.win? ∨ iw'.win? = none) ∧
  OSLocalEffect m m4 os os [(gw.gzBid, 64, 76), (gw.gzBid, 136, 248)] (fun b => b ∈ iw.ownedList) (fun _ => False)
    (fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList) ∧
  (∀ fld, fld ≠ "direct" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "strm" →
    readField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
  (∀ fld, readField? tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
  readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "next_in" =
    readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" ∧
  readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
    readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" ∧
  readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 ∧
  readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
  (∃ j, readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1) ∧
  InflateStateInv tags gEnv m4 (.ptr gw.gzBid 136) iw' ∧
  StreamAccumulatorsInit tags m4 (.ptr gw.gzBid 136) ∧
  readField? tags m4 (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
  readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "msg" = some .null ∧
  readNatField? tags m4 (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
  readNatField? tags m4 (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0

theorem gzr_ownedList_split (g : GzWitness) :
    g.ownedList = (g.gzBid :: g.pathBid :: g.msg?.toList ++ g.in?.toList ++ g.out?.toList) ++
      GzWitness.streamOwnedList g.stream? := rfl

theorem gzr_owned_reset_sub {gw : GzWitness} {iw iw' : InflateWitness}
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid) (hwin : iw'.win? = iw.win? ∨ iw'.win? = none)
    {b : BlockId} (hb : b ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  rw [gzr_ownedList_split] at hb ⊢
  rcases List.mem_append.mp hb with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    rw [hst]
    simp only [GzWitness.streamOwnedList, InflateWitness.ownedList, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl (h.trans hstid)
    · right; rcases hwin with hw | hw
      · rw [← hw]; exact h
      · rw [hw] at h; cases h

theorem gzr_owned_reset_diff {gw : GzWitness} {iw iw' : InflateWitness}
    (hst : gw.stream? = some (.inl iw))
    {b : BlockId} (hb : b ∈ gw.ownedList) (hn : b ∉ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList) :
    b ∈ iw.ownedList := by
  rw [gzr_ownedList_split] at hb hn
  rcases List.mem_append.mp hb with h | h
  · exact absurd (List.mem_append_left _ h) hn
  · rw [hst] at h; exact h

theorem gzr_size_ge8 {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) : 8 ≤ sz := by
  rcases h with ⟨_, _, _, _, _, _, size, want, _, _, _, _, _, _, _, _, _,
    _, _, f3, f4, _, _, _, _, _, _, _, _, _, _, _, b3, _, b5, _⟩
  rw [hszF] at f3; cases f3
  rcases b5 with h0 | h0
  · omega
  · rw [h0]; exact b3

/-- `GzrLookAt` (return `0`) from the reset-tail memory relation at a state satisfying the step precondition. -/
theorem gzr_lookAt_of_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {iw iw' : InflateWitness} {m4 : Mem} {os4 : OSState} {sz : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (R : GzrResetRel prog.tags gEnv m os gw iw iw' m4 os4) :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 0)) m4 os4 := by
  obtain ⟨hos4, hst, hstid, hwin, E, hGS, hGF, hNI, hAI, hdir, hhow, hjunk, hisi, hacc, hhead, hmsg, hmd, hbt⟩ := R
  subst os4
  have hsub : ∀ b, b ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList → b ∈ gw.ownedList :=
    fun b hb => gzr_owned_reset_sub hst hstid hwin hb
  have hiwsub : ∀ b, b ∈ iw.ownedList → b ∈ gw.ownedList := fun b hb => by
    rw [gzr_ownedList_split, hst]; exact List.mem_append_right _ hb
  have herrEq := hstep.1.2.2.errnoBlkEq
  have hne_err : ∀ b, b ∈ gw.ownedList → b ≠ os.errnoBlk := fun b hb => by
    rw [herrEq]; exact (hstep.2.2.2.1 b hb).2
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hTb : ∀ b, TouchesBlock [(gw.gzBid, 64, 76), (gw.gzBid, 136, 248)] b → b = gw.gzBid := by
    rintro b ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  have hgz' : gw.gzBid ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList := by
    simp [GzWitness.ownedList]
  have hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ∉ iw.ownedList → (m.blocks b).isSome = true →
      m4.blocks b = m.blocks b := fun b hb hne hni hs =>
    E.2.2.2.2.1 b hs (fun ht => hne (hTb b ht)) hni (fun hf => hni (gzr_owned_reset_diff hst hf.1 hf.2))
      (hne_err b hb) (fun _ => rfl)
  have hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m4.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => by
      obtain ⟨blk', h1, h2, _⟩ := E.2.2.2.2.2.1 gw.gzBid blk hb (hne_err _ hgzmem)
        (Or.inl ⟨(gw.gzBid, 64, 76), by simp, rfl⟩) (fun hf => hf.2 hgz') (fun _ => rfl)
      exact ⟨blk', h1, h2⟩
  have hinvC := gzr_inv_after_reset hstep.2.1 hst hstid hwin hszF hpos hstep.2.2.1 hkeep hgzm hGS hGF hNI hAI hdir hhow
    hjunk hisi hacc hhead hmsg
  have hmode4 : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide) (by decide)) hstep.2.2.1
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hstep.2.2.2.1 b hb).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have E' := gzAv_osEff_congr (a2 := fun b => b ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList ∧
      b ∉ gw.ownedList) (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList)
    (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => h2 (hsub b h1)⟩) (fun _ => Iff.rfl) E
  have F : FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m4 os
      ({ gw with stream? := some (.inl iw') } : GzWitness) := by
    refine ⟨⟨OSLocalEffect.to_libGlobalsOk hstep.1 E (fun b hm0 _ => ⟨fun ht => hgzm0 b hm0 (hTb b ht ▸ hgzmem),
        fun hm => hgzm0 b hm0 (hiwsub b hm), fun hf => hgzm0 b hm0 hf.1, fun _ => rfl⟩) (fun _ => rfl),
      rfl, rfl, rfl, hinvC, hmode4, fun b hb => hstep.2.2.2.1 b (hsub b hb), fun b hb hn => absurd (hsub b hb) hn,
      fun b hs => ?_, fun b hs => Or.inl hs, ?_, ?_, OSLocalEffect.to_noHeapLeak E (fun b h => h.elim),
      fun size hs hp hmd old ho mb hmb => by rw [hmsg] at hmb; cases hmb⟩, _, _, E', fun b hb => ?_⟩
    · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
      refine ⟨fun h' => h1 (hsub b h'), h2, h3, blk, ?_, hk, hpm⟩
      have hng : b ≠ gw.gzBid := fun he => h1 (he ▸ hgzmem)
      exact (E.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => hng (hTb b ht)) (fun hm => h1 (hiwsub b hm))
        (fun hf => h1 hf.1) h3 (fun _ => rfl)).trans hblk
    · refine OSLocalEffect.to_framePreserved E (fun b _ hna => ⟨fun ht => hna (Or.inl (hTb b ht ▸ hgzmem)),
        fun hm => hna (Or.inl (hiwsub b hm)), fun hf => hna (Or.inl hf.1),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => rfl⟩) (fun b _ _ ha => ha.elim)
    · refine OSLocalEffect.to_stackPostPreserved_lib hstep.1 E rfl (fun b blk hb hk => ⟨fun ht => ?_, fun hm => ?_⟩)
      · have := hTb b ht; subst this
        obtain ⟨g, hg, hgk, _⟩ := hstep.2.1.2.1
        rw [hg] at hb; injection hb with hb; subst hb; rw [hgk] at hk; cases hk
      · obtain ⟨g, hg, hgk, _⟩ := hstep.2.1.owned_heap b (hiwsub b hm)
        rw [hg] at hb; injection hb with hb; subst hb; rw [hgk] at hk; cases hk
    · rcases hb with ht | hm
      · exact Or.inl (hTb b ht ▸ hgzmem)
      · exact Or.inl (hiwsub b hm)
  refine ⟨gw, BitVec.ofInt 32 0, { gw with stream? := some (.inl iw') }, rfl, rfl, hstep, Or.inl (by decide),
    fun hi => gzr_inv_after_reset hi hst hstid hwin hszF hpos hstep.2.2.1 hkeep hgzm hGS hGF hNI hAI hdir hhow
      hjunk hisi hacc hhead hmsg,
    by unfold readIntField?; rw [hGF "pos"], by unfold readIntField?; rw [hGS "skip" (by decide) (by decide) (by decide)
      (by decide)],
    fun _ h1 => absurd h1 (by decide), fun _ _ hh => absurd (hh.symm.trans hhow) (by decide),
    fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, F, fun _ => ⟨sz, 2, ?_, gzr_size_ge8 hstep.2.1 hszF hpos, hhow,
      Or.inr (Or.inr rfl), fun _ => ⟨iw', rfl, hmd, hbt, fun rb h => ⟨rb, h, Or.inr ⟨rfl, fun a0 a' h0 h1 => ?_⟩⟩⟩,
      fun h1 => absurd h1 (by decide)⟩, fun h1 => absurd h1 (by decide),
      Or.inl (gzr_natField_eq (hGS "size" (by decide) (by decide) (by decide) (by decide)))⟩
  · exact readNatField?_of_field_eq (hGS "size" (by decide) (by decide) (by decide) (by decide)) hszF
  · rw [readNatField?_of_field_eq hAI h0] at h1; cases h1; exact Nat.le_refl _

end Zlib.Proof.Gzread
