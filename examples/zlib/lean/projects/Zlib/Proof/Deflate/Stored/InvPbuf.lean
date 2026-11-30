import Zlib.Proof.Deflate.Stored.Spec

/-!
# `deflate_stored`: `DeflateStateInv` transfer across byte writes into `pending_buf`
(`Zlib.Proof.DeflateStoredInvPbuf`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Copy of `DeflateStateInvCore.congr_blocks` where `pending_buf` may change, provided its metadata is
kept, initialized bytes stay initialized, and `sym_next = 0` (so `DeflateSymTreeInv` does not read it). -/
theorem ds_core_pbuf_bytes {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid) (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid) (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpb : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk' : Block, m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      (∀ i, (∃ u : UInt8, pblk.bytes i = .byte u) → ∃ u : UInt8, pblk'.bytes i = .byte u))
    (hsym0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           readField? tags m2 strmPtr "z_stream_s" "adler" = readField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateStateInvCore tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore tags gEnv m2 strmPtr dw := by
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
    obtain ⟨pblk', hb', hk', hp', hs', ha', hby⟩ := hpb a13 qblk
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, pblk',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hb', hk'.trans qkind, hp'.trans qperm, hs' ▸ qsz,
      ha' ▸ qal, fun j hj => hby _ (qb1 j hj), fun j hj => hby _ (qb2 j hj)⟩ <;>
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
  · rcases htreeSym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt, hdt, hblt⟩
    have h0 : symNext = 0 := Option.some.inj (h2.symm.trans hsym0)
    subst h0
    obtain ⟨pblk', hb', _⟩ := hpb pblk hp
    refine ⟨litBuf, 0, optLen, staticLen, pblk', ?_, ?_, ?_, ?_, hb', ho, hs, hm, fun k hk => absurd hk (by simp),
      fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [readNatField?_congr_block tags hst]; exact h1
    · rw [readNatField?_congr_block tags hst]; exact h2
    · rw [readNatField?_congr_block tags hst]; exact h3
    · rw [readNatField?_congr_block tags hst]; exact h4
    · rw [readVal_eq_of_blocks_eq tags hst]; exact hlt i hi
    · rw [readVal_eq_of_blocks_eq tags hst]; exact hdt i hi
    · rw [readVal_eq_of_blocks_eq tags hst]; exact hblt i hi

theorem ds_inv_pbuf_bytes {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid) (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid) (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hsbb : m2.blocks sb = m1.blocks sb)
    (hpb : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk' : Block, m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      (∀ i, (∃ u : UInt8, pblk.bytes i = .byte u) → ∃ u : UInt8, pblk'.bytes i = .byte u))
    (hsym0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (h : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  ⟨ds_core_pbuf_bytes hst hwin hprv hhd hpb hsym0
    ⟨readField?_congr_block tags hsbb, readField?_congr_block tags hsbb, readField?_congr_block tags hsbb,
     readField?_congr_block tags hsbb, readField?_congr_block tags hsbb⟩ h.1,
   DeflateStateRestExtra.congr_blocks hst hhd hprv h.2⟩

/-- A `u8` write into `pending_buf` keeps metadata and initializedness. -/
theorem ds_writeVal_u8 {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {ty : CTy}
    {x : BitVec IntKind.u8.bits} (hty : ty.unqual = .int .u8) (hnc : ty.isConst = false)
    (hb : m.blocks b = some blk) (hw : Sem.writeVal m b off ty (.int .u8 x) = some m') :
    ∃ blk' : Block, m'.blocks b = some blk' ∧
      blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      (∀ i, (∃ u : UInt8, blk.bytes i = .byte u) → ∃ u : UInt8, blk'.bytes i = .byte u) := by
  unfold Sem.writeVal at hw
  simp only [hnc, hb, hty, CTy.intKind?, valAsInt?, bind, Option.bind, guard, Pure.pure, Bool.not_false,
    ↓reduceIte] at hw
  dsimp only [CTy.unqual] at hw
  have hal : Mem.isAligned blk off IntKind.u8.align = true := by
    cases hg : Mem.isAligned blk off IntKind.u8.align
    · simp [hg] at hw
    · rfl
  simp only [hal, ↓reduceIte] at hw
  have heq : BitVec.ofInt IntKind.u8.bits (if IntKind.u8.signed = true then x.toInt else (x.toNat : Int)) = x := by
    show BitVec.ofInt IntKind.u8.bits ((x.toNat : Int)) = x
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwb : m.writeBytes b off (Mem.encodeInt .u8 x) = some m' := by rw [heq] at hw; exact hw
  refine ⟨_, writeBytes_blocks_eq hb hwb, rfl, rfl, rfl, rfl, fun i hi => ?_⟩
  dsimp only
  split
  · next hr =>
    have hi0 : i - off.toInt.toNat = 0 := by
      have : (Mem.encodeInt IntKind.u8 x).length = 1 := rfl
      omega
    rw [hi0]
    exact ⟨_, rfl⟩
  · exact hi

end Zlib.Proof
