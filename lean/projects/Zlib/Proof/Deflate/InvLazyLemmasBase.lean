import Zlib.Proof.Core.FrozenSpecsLazy
import Zlib.Proof.Trees.Core

/-!
# Frame / congruence lemmas for the Lazy deflate invariant (`Zlib.Proof.DeflateInvLazyLemmasBase`)

Copies (renamed `…Lazy`) of the `DeflateStateInvCore` / `DeflateStateInv` / `DeflateStateRestTail`
congruence lemmas of `Invariant.lean` and of the `StackSlotExt` / bit-stream bridges of
`TreesCore.lean`, over `DeflateStateInvLazy` (`FrozenSpecsLazy.lean`). The proofs are verbatim: the two
relaxed sub-clauses are only transported.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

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
  ⟨h.1.congr_blocks hst hhd hprv, h.2.congr_blocks hst hhd⟩

theorem DeflateStateRestExtraLazy.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStateRestExtraLazy tags m1 dw) :
    DeflateStateRestExtraLazy tags m2 dw :=
  ⟨h.1.congr_block hst, h.2.1.congr_blocks hst hhd hprv, h.2.2.congr_block hst⟩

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

namespace TreesCore

open Zlib.Trees Zlib.Proof.Math.Trees

set_option maxRecDepth 4096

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

theorem stackSlotExt_deflateStateInvCoreLazy {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInvCoreLazy prog.tags gEnv m (.ptr sb soff) dw := by
  have hsb_some := DeflateStateInvCoreLazy.strm_blk_some h hinv
  rcases Option.isSome_iff_exists.mp hsb_some with ⟨sblk, hsblk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine DeflateStateInvCoreLazy.congr_blocks
    (fun b hb => hslot.agree b (hslot.not_mem_of_some (hinv.owned_heap b hb).choose_spec.1))
    ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq⟩ hinv

theorem stackSlotExt_deflateStateInvLazy {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hinv : DeflateStateInvLazy prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw := by
  have hsb_some := DeflateStateInvCoreLazy.strm_blk_some h hinv.1
  rcases Option.isSome_iff_exists.mp hsb_some with ⟨sblk, hsblk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine DeflateStateInvLazy.congr_blocks
    (fun b hb => hslot.agree b (hslot.not_mem_of_some (hinv.owned_heap b hb).choose_spec.1))
    ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq⟩ hinv

theorem stackSlotExt_drop_deflateStateInvLazy {tags : TypeEnv} {gEnv : Env}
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
  obtain ⟨blk', hb', hk', _⟩ := hinv_a.owned_heap b hb
  exact dropBlks_blocks_not_mem m_after bs
    (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1

theorem deflateStateInvCoreLazy_congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hinv : DeflateStateInvCoreLazy tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInvCoreLazy tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInvCoreLazy.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb)⟩ hinv

theorem deflateStateInvLazy_congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hinv : DeflateStateInvLazy tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInvLazy tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInvLazy.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb)⟩ hinv

theorem stackSlotExt_deflateStateInvCoreLazy_back {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_not : sb ∉ bs)
    (hinv_m : DeflateStateInvCoreLazy tags gEnv m (.ptr sb soff) dw) :
    DeflateStateInvCoreLazy tags gEnv m_clean (.ptr sb soff) dw := by
  have hsb_c : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb_not).symm
  refine DeflateStateInvCoreLazy.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c⟩ hinv_m
  intro b hb
  obtain ⟨blk, hbm, hbk, _⟩ := hinv_m.owned_heap b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

theorem stackSlotExt_deflateStateInvLazy_back {tags : TypeEnv} {gEnv : Env}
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
  obtain ⟨blk, hbm, hbk, _⟩ := hinv_m.1.owned_heap b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

theorem not_mem_bs_of_heapLz {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hheap : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) : b ∉ bs := fun hm => by
  obtain ⟨sb, hsb, hsk⟩ := hslot.is_stack b hm
  obtain ⟨hb0, hhb0, hhk0⟩ := hheap
  rw [hhb0] at hsb; cases hsb; rw [hhk0] at hsk; cases hsk

theorem _root_.Zlib.Proof.DeflateStateRestTailLazy.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStateRestTailLazy tags m1 dw) :
    DeflateStateRestTailLazy tags m2 dw := by
  rcases h with ⟨⟨hgz, hmatch⟩, hhash, hidle⟩
  refine ⟨⟨?_, ?_⟩, hhash.congr_blocks hst hhd hprv, hidle.congr_block hst⟩
  · intro hnull st hst_f
    rw [readField?_congr_block tags hst] at hnull
    rw [readIntField?_congr_block tags hst] at hst_f
    exact hgz hnull st hst_f
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9


end TreesCore

end Zlib.Proof
