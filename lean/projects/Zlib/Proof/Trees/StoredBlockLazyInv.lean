import Zlib.Proof.Trees.Bundle
import Zlib.Proof.Core.FrozenSpecsLazy

/-!
# Lazy-invariant framing lemmas for `_tr_stored_block` / `_tr_flush_block` (`Zlib.Proof.TreesStoredBlockLazyInv`)

Copies (renamed to `DeflateStateInvLazy`, proofs verbatim) of the `Invariant.lean` congruence / ownership
lemmas and the `TreesCore` stack-slot framing lemmas used by the `_tr_stored_block` and
`_tr_flush_block` proof chains. Names live in `Zlib.Proof.TreesFlushBlockLazy` (so they shadow the
originals inside the copied proofs); no dot notation on the Lazy predicates is introduced here.
-/

namespace Zlib.Proof.TreesFlushBlockLazy

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.Math.Trees
  Zlib.Proof.TreesCore

theorem DeflateStrictHeadCoreLazy.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStrictHeadCoreLazy tags m1 dw) :
    DeflateStrictHeadCoreLazy tags m2 dw := by
  intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f3 f4 f5 f6
  obtain ⟨hh1, hh2⟩ := h lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
  obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt⟩

theorem DeflateStrictHeadExtraLazy.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStrictHeadExtraLazy tags m1 dw) :
    DeflateStrictHeadExtraLazy tags m2 dw :=
  ⟨DeflateStrictHeadCoreLazy.congr_blocks hst hhd hprv h.1, h.2.congr_blocks hst hhd⟩

theorem DeflateStateRestExtraLazy.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStateRestExtraLazy tags m1 dw) :
    DeflateStateRestExtraLazy tags m2 dw :=
  ⟨h.1.congr_block hst, DeflateStrictHeadExtraLazy.congr_blocks hst hhd hprv h.2.1, h.2.2.congr_block hst⟩

theorem DeflateStateInvCoreLazy.owned_heap {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (h : DeflateStateInvCoreLazy tags gEnv m strmPtr dw) :
    ∀ x ∈ dw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  rcases h with ⟨_, ⟨stblk, hst, hstk, hstp, _⟩, _, _, _, _, _, _, _, _, _, _, hwinf, hpbuf, _⟩
  intro x hx
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨stblk, hst, hstk, hstp⟩
  · rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨wblk, hw, hwk, hwp, _⟩, _⟩
    exact ⟨wblk, hw, hwk, hwp⟩
  · rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨pblk, hp, hpk, hpp, _⟩, _⟩
    exact ⟨pblk, hp, hpk, hpp⟩
  · rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_h, hhk, hhp, _⟩, _⟩
    exact ⟨_, hm_h, hhk, hhp⟩
  · rcases hpbuf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hpk, hpp, _⟩
    exact ⟨pblk, hp, hpk, hpp⟩

theorem DeflateStateInvLazy.owned_heap {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (h : DeflateStateInvLazy tags gEnv m strmPtr dw) :
    ∀ x ∈ dw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw :=
  DeflateStateInvCoreLazy.owned_heap h.1

theorem DeflateStateInvCoreLazy.congr_blocks {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           readField? tags m2 strmPtr "z_stream_s" "adler" = readField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateStateInvCoreLazy tags gEnv m1 strmPtr dw) :
    DeflateStateInvCoreLazy tags gEnv m2 strmPtr dw := by
  have hst : m2.blocks dw.stBid = m1.blocks dw.stBid := hpres dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin : m2.blocks dw.winBid = m1.blocks dw.winBid := hpres dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid := hpres dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd : m2.blocks dw.headBid = m1.blocks dw.headBid := hpres dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hpres dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnodup, hh, hs_st, hs_za, hs_zf, hs_op, ⟨ad, had⟩, hstrm, hstatus, hwrap, hgzhd, hsc,
    hwinf, hpbuf, hdescs, htrees, hlt, hdt, hblt, hblc, hdep, hchain, htreeSym⟩
  refine ⟨hnodup, hh.congr_blocks hst, ?_, ?_, ?_, ?_, ⟨ad, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa.1]; exact hs_st
  · rw [hsa.2.1]; exact hs_za
  · rw [hsa.2.2.1]; exact hs_zf
  · rw [hsa.2.2.2.1]; exact hs_op
  · unfold readNatField? at had ⊢; rw [hsa.2.2.2.2]; exact had
  · rw [readField?_congr_block tags hst]; exact hstrm
  · simpa [readIntField?_congr_block tags hst] using hstatus
  · simpa [readIntField?_congr_block tags hst] using hwrap
  · simpa [readField?_congr_block tags hst] using hgzhd
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
    refine ⟨a1, a2, a3, a4, a5, ?_, ?_, r3, ?_, ?_, r6, r7, ?_, r9⟩ <;>
      simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · rcases hwinf with ⟨wb, ws, wm, wz, h1, h2, h3, h4, b1, b2, b3, b4, b5, hw_ptr, hw_blk, hp_ptr, hp_blk, hp_ba, hp_np, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz, ?_, ?_, ?_, ?_, b1, b2, b3, b4, b5, ?_, hw_blk.congr_blocks hwin,
      ?_, hp_blk.congr_blocks hprv, fun blk hb => hp_ba blk (hprv ▸ hb), hp_np.congr_block hprv, ?_, ?_⟩
    · rw [readNatField?_congr_block tags hst]; exact h1
    · rw [readNatField?_congr_block tags hst]; exact h2
    · rw [readNatField?_congr_block tags hst]; exact h3
    · rw [readNatField?_congr_block tags hst]; exact h4
    · rw [readField?_congr_block tags hst]; exact hw_ptr
    · rw [readField?_congr_block tags hst]; exact hp_ptr
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hbl, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f13, f14, f15, f16, f17, f18, f18a, f19⟩
      refine ⟨ih, hb, hs, hm, hsh, hbl, ?_, ?_, ?_, ?_, ?_, g1, g2, g3, g4, g5, g6, g7, ?_, hhd ▸ f14, f15, f16, f17, f18, f18a, ?_⟩
      · rw [readNatField?_congr_block tags hst]; exact f1
      · rw [readNatField?_congr_block tags hst]; exact f2
      · rw [readNatField?_congr_block tags hst]; exact f3
      · rw [readNatField?_congr_block tags hst]; exact f4
      · rw [readNatField?_congr_block tags hst]; exact f5
      · rw [readField?_congr_block tags hst]; exact f13
      · intro i hi
        rcases f19 i hi with ⟨hv, hrv, hlt⟩
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, qblk, qbytes⟩
      refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, hwin ▸ qblk, qbytes⟩ <;>
        simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
        assumption
  · rcases hpbuf with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, qblk, qkind, qperm, qsz, qal, qb1, qb2⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hpbf ▸ qblk, qkind, qperm, qsz, qal, qb1, qb2⟩ <;>
      simp only [readField?_congr_block tags hst, readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · rcases hdescs with ⟨b1, b2, b3, l1, l2, l3, r1, r2, r3, r4, r5, r6⟩
    refine ⟨b1, b2, b3, l1, l2, l3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [readVal_eq_of_blocks_eq tags hst] <;>
      assumption
  · rcases htrees with ⟨a1, a2, a3, a4, a5, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    refine ⟨a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_, ?_, c1, c2, c3, c4⟩ <;>
      simp only [readVal_eq_of_blocks_eq tags hst, readIntField?_congr_block tags hst] <;>
      assumption
  · intro i hi; rcases hlt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hdt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hblt i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1, by rw [readVal_eq_of_blocks_eq tags hst]; exact h2⟩
  · intro i hi; rcases hblc i hi with ⟨bv, h1⟩
    exact ⟨bv, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1⟩
  · intro i hi; rcases hdep i hi with ⟨bv, h1⟩
    exact ⟨bv, by rw [readVal_eq_of_blocks_eq tags hst]; exact h1⟩
  · intro lvl mt ws hs str ins h1 h2 h3 h4 h5 h6
    simp only [readIntField?_congr_block tags hst, readNatField?_congr_block tags hst] at h1 h2 h3 h4 h5 h6
    obtain ⟨hc3, hc4⟩ := hchain lvl mt ws hs str ins h1 h2 h3 h4 h5 h6
    exact ⟨fun ho => (hc3 ho).congr_blocks hhd hprv, fun ha => (hc4 ha).congr_blocks hhd hprv⟩
  · exact htreeSym.congr_blocks hst hpbf

theorem DeflateStateInvLazy.congr_blocks {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           readField? tags m2 strmPtr "z_stream_s" "adler" = readField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateStateInvLazy tags gEnv m1 strmPtr dw) :
    DeflateStateInvLazy tags gEnv m2 strmPtr dw :=
  ⟨DeflateStateInvCoreLazy.congr_blocks hpres hsa h.1,
   DeflateStateRestExtraLazy.congr_blocks
     (hpres dw.stBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.headBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.prevBid (by simp [DeflateWitness.ownedList])) h.2⟩

theorem DeflateStateInvCoreLazy.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m strmPtr dw) :
    StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty := by
  have hok := internalStateLayoutOK_of_init h
  have hrf_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some strmPtr :=
    hinv.2.2.2.2.2.2.2.1
  unfold readField? at hrf_strm
  rw [h.base.prog_tags_eq, fieldLayout_internal_state_strm, ← h.base.prog_tags_eq] at hrf_strm
  simp only [Int.ofNat_zero, bind, Option.bind] at hrf_strm
  have hrd_ptr : Sem.readVal prog.tags m dw.stBid 0
      (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))) = some strmPtr := by
    simpa [Sem.readVal, CTy.unqual] using hrf_strm
  exact HeapRwBlock.to_structAt_of_aligned hok hinv.2.1
    (fun blk hb => isAligned_8_of_readVal_ptr hb hrd_ptr)

theorem DeflateStateInvCoreLazy.stBid_ne_pbufBid {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInvCoreLazy tags gEnv m strmPtr dw) :
    dw.stBid ≠ dw.pbufBid := by
  have hnd := hinv.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd
  exact hnd.1.2.2.2

theorem DeflateStateInvCoreLazy.strm_blk_some {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m (.ptr sb soff) dw) :
    (m.blocks sb).isSome = true := by
  have hst_f := hinv.2.2.1
  cases hb : m.blocks sb with
  | some _ => rfl
  | none =>
    exfalso
    unfold readField? Sem.readVal Mem.readBytes at hst_f
    rw [h.base.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
    simp [hb, CTy.unqual] at hst_f

theorem stackSlotExt_deflateStateInv {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hinv : DeflateStateInvLazy prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw := by
  have hsb_some := DeflateStateInvCoreLazy.strm_blk_some h hinv.1
  rcases Option.isSome_iff_exists.mp hsb_some with ⟨sblk, hsblk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine DeflateStateInvLazy.congr_blocks
    (fun b hb => hslot.agree b (hslot.not_mem_of_some (DeflateStateInvLazy.owned_heap hinv b hb).choose_spec.1))
    ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq⟩ hinv

theorem stackSlotExt_drop_deflateStateInv {tags : TypeEnv} {gEnv : Env}
    {m_clean m m_after : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hsb_not : sb ∉ bs)
    (hinv_a : DeflateStateInvLazy tags gEnv m_after (.ptr sb soff) dw) :
    DeflateStateInvLazy tags gEnv (dropBlks m_after bs) (.ptr sb soff) dw := by
  have hsb_eq : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs hsb_not
  refine DeflateStateInvLazy.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq⟩ hinv_a
  intro b hb
  obtain ⟨blk', hb', hk', _⟩ := DeflateStateInvLazy.owned_heap hinv_a b hb
  exact dropBlks_blocks_not_mem m_after bs
    (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1

theorem deflateStateInv_congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hinv : DeflateStateInvLazy tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInvLazy tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInvLazy.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb)⟩ hinv

theorem stackSlotExt_deflateStateInv_back {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_not : sb ∉ bs)
    (hinv_m : DeflateStateInvLazy tags gEnv m (.ptr sb soff) dw) :
    DeflateStateInvLazy tags gEnv m_clean (.ptr sb soff) dw := by
  have hsb_c : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb_not).symm
  refine DeflateStateInvLazy.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c⟩ hinv_m
  intro b hb
  obtain ⟨blk, hbm, hbk, _⟩ := DeflateStateInvCoreLazy.owned_heap hinv_m.1 b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

/-- Strengthening: the Lazy invariant at `m'` is the full invariant when the full invariant held at `m`,
the eight fields read by the two relaxed clauses and the `head` block are unchanged, and the
`level ≠ 0 ∨ matches = 0` guard of the strict head clause at `m'` already held at `m`. -/
theorem deflateStateInv_of_lazy {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {strmPtr : Val}
    {dw : DeflateWitness}
    (hfull : DeflateStateInv tags gEnv m strmPtr dw)
    (hlazy : DeflateStateInvLazy tags gEnv m' strmPtr dw)
    (hf : ∀ fld ∈ (["level", "hash_size", "w_size", "strstart", "insert", "match_available",
        "match_length", "match_start"] : List String),
      readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hmt : ∀ lv mt', readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some lv →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some mt' →
      (lv ≠ 0 ∨ mt' = 0) →
      ∃ mt, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt ∧
        (lv ≠ 0 ∨ mt = 0)) :
    DeflateStateInv tags gEnv m' strmPtr dw := by
  have hrn : ∀ fld ∈ (["level", "hash_size", "w_size", "strstart", "insert", "match_available",
        "match_length", "match_start"] : List String),
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hfl => by
    unfold readNatField?; rw [hf fld hfl]
  have hri : ∀ fld ∈ (["level", "hash_size", "w_size", "strstart", "insert", "match_available",
        "match_length", "match_start"] : List String),
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hfl => by
    unfold readIntField?; rw [hf fld hfl]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      whash,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, _, q12, q13⟩⟩,
    rest⟩ := hlazy.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, wsize0, _, _, _, v2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, matchLen0, _, matchAvail0, strstart0, matchStart0, _, _, _, _, _, _, _, _, _, _,
        _, s2, _, s4, s5, s6, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, hd0, _, _⟩⟩, _⟩ := hfull.1
  have e1 : wsize0 = wsize := Option.some.inj (v2.symm.trans ((hrn "w_size" (by simp)).symm.trans w2))
  have e2 : matchLen0 = matchLen := Option.some.inj (s2.symm.trans ((hrn "match_length" (by simp)).symm.trans r2))
  have e3 : matchAvail0 = matchAvail :=
    Option.some.inj (s4.symm.trans ((hri "match_available" (by simp)).symm.trans r4))
  have e4 : strstart0 = strstart := Option.some.inj (s5.symm.trans ((hrn "strstart" (by simp)).symm.trans r5))
  have e5 : matchStart0 = matchStart :=
    Option.some.inj (s6.symm.trans ((hrn "match_start" (by simp)).symm.trans r6))
  subst e1 e2 e3 e4 e5
  refine ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize0, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      whash,
      ⟨blockStart, matchLen0, prevMatch, matchAvail0, strstart0, matchStart0, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, hd0, q12, q13⟩⟩,
    rest⟩, hlazy.2.1, ⟨?_, hlazy.2.2.1.2⟩, hlazy.2.2.2⟩
  intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  obtain ⟨_, hslid⟩ := hlazy.2.2.1.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  refine ⟨fun ho i hi => ?_, hslid⟩
  obtain ⟨mt0, hmt0, ho0⟩ := hmt lv mt f1 f2 ho
  rw [hri "level" (by simp)] at f1
  rw [hrn "hash_size" (by simp)] at f3
  rw [hrn "w_size" (by simp)] at f4
  rw [hrn "strstart" (by simp)] at f5
  rw [hrn "insert" (by simp)] at f6
  obtain ⟨hh1, _⟩ := hfull.2.2.1.1 lv mt0 hs ws ss ins f1 hmt0 f3 f4 f5 f6
  obtain ⟨hv, hrv, hlt⟩ := hh1 ho0 i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt⟩

theorem tfb_inv_unique {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strm1 strm2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInvLazy tags gEnv m strm1 dw1) (h2 : DeflateStateInvLazy tags gEnv m strm2 dw2)
    (hst : dw1.stBid = dw2.stBid) : strm1 = strm2 ∧ dw1 = dw2 := by
  rcases h1.1 with ⟨_, _, _, _, _, _, _, r_s1, _, _, _, _, hw1, hp1, _⟩
  rcases h2.1 with ⟨_, _, _, _, _, _, _, r_s2, _, _, _, _, hw2, hp2, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w1, _, r_p1, _, _, _, hh1, _⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w2, _, r_p2, _, _, _, hh2, _⟩
  rcases hh1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h1, _⟩
  rcases hh2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h2, _⟩
  rcases hp1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b1, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b2, _⟩
  rw [hst] at r_s1 r_w1 r_p1 r_h1 r_b1
  have es : strm1 = strm2 := Option.some.inj (r_s1.symm.trans r_s2)
  have ew : dw1.winBid = dw2.winBid := (Val.ptr.inj (Option.some.inj (r_w1.symm.trans r_w2))).1
  have ep : dw1.prevBid = dw2.prevBid := (Val.ptr.inj (Option.some.inj (r_p1.symm.trans r_p2))).1
  have eh : dw1.headBid = dw2.headBid := (Val.ptr.inj (Option.some.inj (r_h1.symm.trans r_h2))).1
  have eb : dw1.pbufBid = dw2.pbufBid := (Val.ptr.inj (Option.some.inj (r_b1.symm.trans r_b2))).1
  refine ⟨es, ?_⟩
  cases dw1; cases dw2; dsimp only at hst ew ep eh eb; subst hst ew ep eh eb; rfl

theorem tfb_distinct {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} (hinv : DeflateStateInvLazy tags gEnv m (.ptr sb soff) dw) (hsb : sb ∉ dw.ownedList) :
    dw.winBid ≠ dw.stBid ∧ dw.prevBid ≠ dw.stBid ∧ dw.headBid ≠ dw.stBid ∧ dw.pbufBid ≠ dw.stBid ∧
    dw.winBid ≠ dw.pbufBid ∧ dw.prevBid ≠ dw.pbufBid ∧ dw.headBid ≠ dw.pbufBid ∧
    sb ≠ dw.stBid ∧ sb ≠ dw.pbufBid := by
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd hsb
  exact ⟨fun e => hnd.1.1 e.symm, fun e => hnd.1.2.1 e.symm, fun e => hnd.1.2.2.1 e.symm,
    fun e => hnd.1.2.2.2 e.symm, hnd.2.1.2.2, hnd.2.2.1.2, hnd.2.2.2.1, hsb.1, hsb.2.2.2.2⟩

end Zlib.Proof.TreesFlushBlockLazy
