import Zlib.Proof.Deflate.Main.Init.Tail

/-!
# `deflate()` — INIT_STATE tail: semantic obligations (`Zlib.Proof.DeflateMainInitSem`)

Fields of `DMInitSem` proved here: `strm`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_tc_le {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {off : Int64} {ty : CTy}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (htc : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm id
    refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.symm ▸ hperm, ?_, ?_⟩
    · simpa [Mem.inBounds, hmeta.1] using hin
    · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hnot := not_or.mp htm
    exact ⟨b, off, blk, rfl, (hpres b (by simp [hb]) hnot.1 hnot.2 id).trans hb, hperm, hin, hal⟩

theorem dm_tc_psm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {args : List Val} {p : Val} {ty : CTy}
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 m os args .void m' os)
    (htc : TypedCell prog.tags m p ty) : TypedCell prog.tags m' p ty := by
  obtain ⟨_, _, _, hle⟩ := hpo
  rcases htc with ⟨b, off, blk, rfl, hb⟩
  exact dm_tc_le hle ⟨b, off, blk, rfl, hb⟩

theorem dmITc_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMDictOut prog gEnv m0 os0 m6 m7 os st → TypedCell prog.tags m7 (.ptr sb soff) (.structTy "z_stream_s") := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 E hd
  obtain ⟨hpre, _, _, _, hmu, _, _, _, _, _, hmut, _, hdw, hinv, hinv3, h4, _, h6, _, _, hpo⟩ := E
  subst hdw
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid hstO
  have tc1 : TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, off, blk, hp, hb, h1, h2, h3⟩; exact ⟨b, off, blk, hp, (hmu.2 b).trans hb, h1, h2, h3⟩
  have tc3 := dm_tc_le (LocalEffect.of_memMutRange (os := os) hmut (by rw [hmu.2]; simp [hstb])) tc1
  have tc4 : TypedCell prog.tags m4 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases h4 with ⟨rfl, _⟩ | ⟨_, _, _, hfp, _⟩
    · exact tc3
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle, _⟩ := hfp.2
      exact dm_tc_le hle tc3
  have hinv4 := dm4St_inv h4 hinv3
  obtain ⟨st4blk, hst4, _⟩ := hinv4.owned_heap dw.stBid hstO
  have tc5 : TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases h6 with rfl | ⟨_, _, hm, _⟩
    · exact tc4
    · exact dm_tc_le (LocalEffect.of_memMutRange (os := os) hm (by simp [hst4])) tc4
  have tc6 := dm_tc_psm hpo tc5
  rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
  · exact tc6
  · exact dm_tc_psm p2 (dm_tc_psm p1 tc6)

theorem dmIStrm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMDictOut prog gEnv m0 os0 m6 m7 os st →
    StructAt prog.tags m7 sb soff zStreamSchema true (dmSV prog.tags m7 sb soff) := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 E hd
  obtain ⟨hpre, _, _, _, hmu, _, _, _, _, _, hmut, _, hdw, hinv, hinv3, h4, _, h6, _, _, hpo⟩ := E
  subst hdw
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid hstO
  have tc1 : TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, off, blk, hp, hb, h1, h2, h3⟩; exact ⟨b, off, blk, hp, (hmu.2 b).trans hb, h1, h2, h3⟩
  have tc3 := dm_tc_le (LocalEffect.of_memMutRange (os := os) hmut (by rw [hmu.2]; simp [hstb])) tc1
  have tc4 : TypedCell prog.tags m4 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases h4 with ⟨rfl, _⟩ | ⟨_, _, _, hfp, _⟩
    · exact tc3
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle, _⟩ := hfp.2
      exact dm_tc_le hle tc3
  have hinv4 := dm4St_inv h4 hinv3
  obtain ⟨st4blk, hst4, _⟩ := hinv4.owned_heap dw.stBid hstO
  have tc5 : TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases h6 with rfl | ⟨_, _, hm, _⟩
    · exact tc4
    · exact dm_tc_le (LocalEffect.of_memMutRange (os := os) hm (by simp [hst4])) tc4
  have tc6 := dm_tc_psm hpo tc5
  have tc7 : TypedCell prog.tags m7 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
    · exact tc6
    · exact dm_tc_psm p2 (dm_tc_psm p1 tc6)
  have hs := typedCell_to_structAt_zStream h tc7
  refine ⟨hs.layoutOK, hs.cell, fun f v hmem hv => ?_⟩
  unfold dmSV at hv
  split at hv
  · exact readVal_of_readField?_schema hs.layoutOK rfl (hs.layoutOK.field?_of_mem hmem) hv
  · cases hv

theorem dmCore_congr_adler {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           ∃ ad, readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad)
    (h : DeflateStateInvCore tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore tags gEnv m2 strmPtr dw := by
  have hst : m2.blocks dw.stBid = m1.blocks dw.stBid := hpres dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin : m2.blocks dw.winBid = m1.blocks dw.winBid := hpres dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid := hpres dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd : m2.blocks dw.headBid = m1.blocks dw.headBid := hpres dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hpres dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnodup, hh, hs_st, hs_za, hs_zf, hs_op, _, hstrm, hstatus, hwrap, hgzhd, hsc,
    hwinf, hpbuf, hdescs, htrees, hlt, hdt, hblt, hblc, hdep, hchain, htreeSym⟩
  refine ⟨hnodup, hh.congr_blocks hst, ?_, ?_, ?_, ?_, hsa.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa.1]; exact hs_st
  · rw [hsa.2.1]; exact hs_za
  · rw [hsa.2.2.1]; exact hs_zf
  · rw [hsa.2.2.2.1]; exact hs_op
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


/-- `DeflateStateInv` survives a change of `strm->adler` (the five stream fields other than `adler` kept). -/
theorem dmInv_congr_adler {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hpres : ∀ b, b ∈ dw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
           ∃ ad, readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad)
    (h : DeflateStateInv tags gEnv m1 strmPtr dw) :
    DeflateStateInv tags gEnv m2 strmPtr dw :=
  ⟨dmCore_congr_adler hpres hsa h.1,
   DeflateStateRestExtra.congr_blocks
     (hpres dw.stBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.headBid (by simp [DeflateWitness.ownedList]))
     (hpres dw.prevBid (by simp [DeflateWitness.ownedList])) h.2⟩

/-- A `putShortMSB` call keeps the invariant (for the stream the state points back to). -/
theorem dm_psm_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {v : BitVec IntKind.u32.bits} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .u32 v] .void m' os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∀ fld, fld ≠ "pending" → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ p, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some (p + 2)) ∧
    (∀ b, (m.blocks b).isSome → b ≠ dw.stBid → b ≠ dw.pbufBid → m'.blocks b = m.blocks b) := by
  obtain ⟨⟨_, _, _, sPtr', bval', strmPtr', dw', pend', hargs', hsp', hinvA, hinvB, hpdA, hpdB, hT, hfp, _⟩, _⟩ := hpo
  injection hargs' with e3 _; subst e3
  injection hsp' with e4 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e4] at hs2
  rw [hs1] at hs2; injection hs2 with e5; subst e5
  have e6 := deflateStateInv_unique_de hinv hinvA; subst e6
  refine ⟨hinvB, hT, fun p hp => by rw [hpdA] at hp; injection hp with hp; subst hp; exact hpdB, ?_⟩
  intro b hb h1 h2
  exact hfp.1 b hb (by rintro (e | e) <;> contradiction)

theorem dm_dict_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m6 m7 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hd : DMDictOut prog gEnv m0 os0 m6 m7 os dw.stBid)
    (hinv : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw) :
    DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw ∧
    (∀ b, (m6.blocks b).isSome → b ≠ dw.stBid → b ≠ dw.pbufBid → m7.blocks b = m6.blocks b) ∧
    (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld) := by
  rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, a, b, m6', p1, p2⟩
  · exact ⟨hinv, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨i1, t1, _, f1⟩ := dm_psm_inv p1 hinv
    obtain ⟨i2, t2, _, f2⟩ := dm_psm_inv p2 i1
    refine ⟨i2, fun x hx h1 h2 => ?_, fun fld hf => (t2 fld hf).trans (t1 fld hf)⟩
    have e1 := f1 x hx h1 h2
    exact (f2 x (by rw [e1]; exact hx) h1 h2).trans e1

/-- Tracked stream fields survive the `adler` write. -/
theorem dm_sv_rd {tags : TypeEnv} {m7 m8 : Mem} {sb : BlockId} {soff : Int64} {bv : BitVec IntKind.u64.bits}
    {fld : String} {v : Val}
    (hs8 : StructAt tags m8 sb soff zStreamSchema true ((dmSV tags m7 sb soff).set "adler" (.int .u64 bv)))
    (hf : fld ∈ dmSVF) (hv : readField? tags m7 (.ptr sb soff) "z_stream_s" fld = some v) :
    readField? tags m8 (.ptr sb soff) "z_stream_s" fld = some v := by
  obtain ⟨fd, hfd⟩ : ∃ fd, zStreamSchema.field? fld = some fd := by
    have hf' := hf
    simp only [dmSVF, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by deflate_schema_field_tac⟩
  refine structAt_readField?_eq hs8 rfl hfd ?_
  have hne : fld ≠ "adler" := by rintro rfl; simp [dmSVF] at hf
  rw [FieldVals.set_ne _ _ hne]; unfold dmSV; simp only [hf, ↓reduceIte]; exact hv

/-- The invariant after `strm->adler = adler32(0, Z_NULL, 0)`. -/
theorem dm_inv8 {prog : Prog} {gEnv : Env} {m7 m7' m8 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {lo hi : Nat} {bv : BitVec IntKind.u64.bits}
    (hinv : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hro : ROExt m7 m7')
    (hs8 : StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv)))
    (hmut : MemMutRange m7' m8 sb lo hi) :
    DeflateStateInv prog.tags gEnv m8 (.ptr sb soff) dw := by
  obtain ⟨_, _, hS, hZA, hZF, ⟨op, hOP, _⟩, _⟩ := hinv.1
  have rd : ∀ fld v, fld ∈ dmSVF → readField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld = some v →
      readField? prog.tags m8 (.ptr sb soff) "z_stream_s" fld = some v := fun fld v hf hv => dm_sv_rd hs8 hf hv
  refine dmInv_congr_adler (m1 := m7) (fun b hb => ?_) ⟨?_, ?_, ?_, ?_, ?_⟩ hinv
  · have hbne : b ≠ sb := fun e => hsbo (e ▸ hb)
    obtain ⟨blk, hblk, _⟩ := hinv.owned_heap b hb
    exact (hmut.2.1 b hbne).trans (hro.2.1 b (lt_nextBlock_of_some hblk))
  · rw [rd _ _ (by simp [dmSVF]) hS, hS]
  · rw [rd _ _ (by simp [dmSVF]) hZA, hZA]
  · rw [rd _ _ (by simp [dmSVF]) hZF, hZF]
  · rw [rd _ _ (by simp [dmSVF]) hOP, hOP]
  · refine ⟨bv.toNat, ?_⟩
    unfold readNatField?
    rw [structAt_readField?_eq hs8 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)]
    simp [IntKind.signed]

/-- `internal_state` cell from the invariant. -/
theorem dm_stCell {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv.1.2.1
  refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
  intro blk' hb'
  have rStrm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    dm_inv_strm hinv
  have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
  rw [h0] at hrs
  exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs

theorem dmI_inv8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (hd : DMDictOut prog gEnv m0 os0 m6 m7 os st) (hro : ROExt m7 m7')
    (hs8 : ∃ bv : BitVec IntKind.u64.bits,
      StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv)))
    (hm8 : MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8)) :
    DeflateStateInv prog.tags gEnv m8 (.ptr sb soff) dw ∧ sb ∉ dw.ownedList ∧ dw.stBid ≠ os.errnoBlk ∧
    DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw := by
  obtain ⟨hpre, _, _, _, _, hlibc, _, _, _, _, _, _, hdw, hinv, _, _, _, _, hinv5, _, hpo⟩ := E
  subst hdw
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have i6 := (dm_psm_inv hpo hinv5).1
  have i7 := (dm_dict_inv hd i6).1
  obtain ⟨bv, hs⟩ := hs8
  exact ⟨dm_inv8 i7 hsbo hro hs hm8, hsbo, hne, i7⟩

theorem dmIStCell_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMDictOut prog gEnv m0 os0 m6 m7 os st → ROExt m7 m7' →
    (∃ bv : BitVec IntKind.u64.bits,
      StructAt prog.tags m8 sb soff zStreamSchema true ((dmSV prog.tags m7 sb soff).set "adler" (.int .u64 bv))) →
    MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    StructAt prog.tags m8 st 0 internalStateSchema true FieldVals.empty := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 E hd hro hs8 hm8
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := dm_stCell h (dmI_inv8 E hd hro hs8 hm8).1
  rw [hdw] at this; exact this

/-- The invariant after `s->status = BUSY_STATE`. -/
theorem dmI_inv9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 : Mem}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st) :
    DeflateStateInv prog.tags gEnv m9 (.ptr sb soff) dw := by
  obtain ⟨hd, hro, hs8, hm8, hm9, hst9⟩ := C
  obtain ⟨i8, hsbo, hne, _⟩ := dmI_inv8 E hd hro hs8 hm8
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs42 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpo := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst hdw
  have i6 := (dm_psm_inv hpo hinv5).1
  have t6 := (dm_psm_inv hpo hinv5).2.1
  have t7 := (dm_dict_inv hd i6).2.2
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hst8 : m8.blocks dw.stBid = m7.blocks dw.stBid := by
    obtain ⟨blk, hblk, _⟩ := (dm_dict_inv hd i6).1.owned_heap dw.stBid hstO
    have hbne : dw.stBid ≠ sb := fun e => hsbo (e ▸ hstO)
    exact (hm8.2.1 _ hbne).trans (hro.2.1 _ (lt_nextBlock_of_some hblk))
  have e8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" := by
    unfold readIntField?; rw [readField?_congr_block _ hst8, t7 _ (by decide), t6 _ (by decide)]
  exact dm_inv_after_status h i8 hsbo hne hm9 hst9 (by rw [e8, hs42]; simp)

theorem dmIPend_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    ∃ p, readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p ∧
      StructAt prog.tags m10 st 0 internalStateSchema true FieldVals.empty := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 E C hpo
  have i9 := dmI_inv9 h E C
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨⟨_, _, _, sp, sb2, soff2, dw2, _, _, _, _, _, pend', _, _, hargs, hpt, hiA, hiB, _, _, _, _, _, _, _, _,
    hpd', _⟩, _⟩ := hpo
  injection hargs with e1 _; subst e1; injection hpt with e2 e3; subst e2 e3
  have e := deflateStateInv_unique_de hiA i9; subst e
  exact ⟨pend', hpd', dm_stCell h hiB⟩

/-- Remaining semantic obligations of the INIT_STATE tail (the `strm`, `stCell`, `pend` fields of
`DMInitSem` are proved). -/
structure DMInitSemR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  ffpPre : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FlushPendingPre prog gEnv m0 os0 m9 os [.ptr sb soff]
  ret : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os
  fall : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some 0 →
    DMGzPre prog gEnv m0 os0 m3 m10 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw

theorem dmInitSem_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (r : DMInitSemR prog gEnv m0 os0) : DMInitSem prog gEnv m0 os0 :=
  ⟨dmIStrm_of h, dmIStCell_of h, r.ffpPre, dmIPend_of h, r.ret, r.fall⟩

end Zlib.Proof
