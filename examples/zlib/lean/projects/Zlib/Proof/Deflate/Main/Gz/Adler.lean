import Zlib.Proof.Deflate.Main.Gz.Hcrc

/-!
# `deflate()` — `DeflateStateInv` after a `strm->adler` write (`Zlib.Proof.DeflateMainGzAdler`)

`dmg_core_adler`: a copy of `DeflateStateInvCore.congr_blocks` in which `strm->adler` may change (it only needs
to stay readable). `dmg_inv_adler`: the full invariant after an `adler` write.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmg_core_adler {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque")
    (had' : ∃ ad, readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad)
    (h : DeflateStateInvCore tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore tags gEnv m2 strmPtr dw := by
  have hst : m2.blocks dw.stBid = m1.blocks dw.stBid := hpres dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin : m2.blocks dw.winBid = m1.blocks dw.winBid := hpres dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid := hpres dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd : m2.blocks dw.headBid = m1.blocks dw.headBid := hpres dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hpres dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnodup, hh, hs_st, hs_za, hs_zf, hs_op, _, hstrm, hstatus, hwrap, hgzhd, hsc,
    hwinf, hpbuf, hdescs, htrees, hlt, hdt, hblt, hblc, hdep, hchain, htreeSym⟩
  refine ⟨hnodup, hh.congr_blocks hst, ?_, ?_, ?_, ?_, had', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa.1]; exact hs_st
  · rw [hsa.2.1]; exact hs_za
  · rw [hsa.2.2.1]; exact hs_zf
  · rw [hsa.2.2.2]; exact hs_op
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


theorem dmg_inv_adler {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque")
    (had' : ∃ ad, readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad)
    (h : DeflateStateInv tags gEnv m1 strmPtr dw) : DeflateStateInv tags gEnv m2 strmPtr dw :=
  ⟨dmg_core_adler hpres hsa had' h.1,
   DeflateStateRestExtra.congr_blocks
     (hpres dw.stBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.headBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.prevBid (by simp [DeflateWitness.ownedList])) h.2⟩

end Zlib.Proof.DeflateMainGz
