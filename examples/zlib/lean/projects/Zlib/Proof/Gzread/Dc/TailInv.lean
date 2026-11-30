import Zlib.Proof.Gzread.Dc.TransC

/-! # `gz_decomp` (4): the `gz_state` invariant after the tail stores (`Zlib.Proof.GzreadDcTailInv`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The `gz_state` invariant (`checkReadX = false`) after the tail stores of `gz_decomp`. -/
theorem gzd_inv_after_tail {tags : TypeEnv} {gEnv : Env} {m m4 : Mem} {gw : GzWitness}
    {iw iw' : InflateWitness} {sz : Nat}
    (h : GzStateInvBase false true true tags gEnv m gw)
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid)
    (hwin : iw'.win? = iw.win? ∨ (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ wb ∉ gw.ownedList))
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hX0 : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ∉ iw.ownedList → gw.out? ≠ some b →
      (m.blocks b).isSome = true → m4.blocks b = m.blocks b)
    (hout4 : ∀ ob blk, gw.out? = some ob → m.blocks ob = some blk → ∃ blk', m4.blocks ob = some blk' ∧
      blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧ blk'.size = blk.size ∧ blk'.align = blk.align)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m4.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    {xH : Nat} (hxH : readNatField? tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some xH)
    (hbnd : ∀ xPos, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      0 ≤ xPos + (xH : Int) ∧ xPos + (xH : Int) ≤ 2 ^ 63)
    (hhowF : ∃ hw, readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some hw ∧ (hw = 0 ∨ hw = 2))
    (hGS : ∀ fld, fld ≠ "strm" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "x" →
      readField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hjunk : ∃ j, readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1)
    (hGFpos : readField? tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos")
    (hAIle : readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      readNatField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hNIC : ∀ inBid inBlk, gw.in? = some inBid → m.blocks inBid = some inBlk →
      ∃ nextIn availIn, readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ sz, nextIn = .ptr inBid (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr inBid (Int64.ofNat o) ∧ o + availIn ≤ sz ∧
           ∀ j < availIn, ∃ u : UInt8, inBlk.bytes (o + j) = .byte u)))
    (hisi : InflateStateInv tags gEnv m4 (.ptr gw.gzBid 136) iw')
    (hacc : StreamAccumulatorsInit tags m4 (.ptr gw.gzBid 136))
    (hhead : readField? tags m4 (.ptr iw'.stBid 0) "inflate_state" "head" = some .null)
    (hmsgS : ∃ smsg, readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "msg" = some smsg ∧
      (smsg = .null ∨ ∃ mb mblk, smsg = .ptr mb 0 ∧ m4.blocks mb = some mblk ∧
        mblk.kind = .global ∧ mblk.perm = .ro ∧ ∃ mlen, m4.strlenAt mb 0 = some mlen)) :
    GzStateInvBase false false true tags gEnv m4 { gw with stream? := some (.inl iw') } := by
  have hnd' := gzd_owned_nodup_win h.1 hst hstid hwin
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hkO : ∀ b, b ∈ gw.gzBid :: gw.pathBid :: gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList → b ≠ gw.gzBid →
      gw.out? ≠ some b → (m.blocks b).isSome = true → m4.blocks b = m.blocks b :=
    fun b hb hne hno hs => hkeep b (by simp only [GzWitness.ownedList]; exact List.mem_append_left _ hb) hne
      (gzr_notin_stream hnd0 hst hb) hno hs
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hpa_no : gw.out? ≠ some gw.pathBid := fun ho => by
    simp only [GzWitness.ownedList, ho] at hnd0
    have h2 := (List.nodup_cons.mp hnd0).2
    exact (List.nodup_cons.mp h2).1 (by simp)
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, hmsg, hrest⟩
  have hpa := hkO gw.pathBid (by simp) hpa_ne hpa_no (by obtain ⟨blk, hb, _⟩ := hpb; rw [hb]; rfl)
  have hRI : ∀ {fld z}, fld ≠ "strm" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "x" →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf hf2 hf3 hf4 h => readIntField?_of_field_eq (hGS _ hf hf2 hf3 hf4) h
  have hRN : ∀ {fld z}, fld ≠ "strm" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "x" →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf hf2 hf3 hf4 h => readNatField?_of_field_eq (hGS _ hf hf2 hf3 hf4) h
  refine ⟨hnd', ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
    ⟨plen, hpb.congr_blocks hpa, strlenAt_congr_block hpa hps,
      by rw [hGS "path" (by decide) (by decide) (by decide) (by decide)]; exact hpf⟩, ?_, ?_⟩
  · cases hmw : gw.msg? with
    | none =>
      dsimp only; rw [hmw] at hmsg
      rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hmsg
    | some mb =>
      dsimp only; rw [hmw] at hmsg
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      have hmbne : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd0; exact (List.nodup_cons.mp hnd0).1 (by simp)
      have hmbno : gw.out? ≠ some mb := fun ho => gzd_msg_ne_out hnd0 hmw ho
      have hmb := hkO mb (by simp [hmw]) hmbne hmbno (by obtain ⟨blk, hb, _⟩ := hm_blk; rw [hb]; rfl)
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    rw [hszF] at f3; cases f3
    rw [hmodeF] at f1; cases f1
    rw [hX0] at f12; cases f12
    obtain ⟨_, _, start, eof, _, _, j3, j4, js, _, _, _, _, jeof⟩ := hmr rfl
    obtain ⟨j', hj', hj1, hj2⟩ := hjunk
    obtain ⟨hw', hhw', hhw2⟩ := hhowF
    obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout, hst0, hib, hik, hip, hisz, hial, hinf,
      hob, hok, hop, hosz, hoal, houf, _, _, _, _, _, hcx⟩ := hread ⟨hpos, rfl⟩
    rw [hst] at hst0; cases hst0
    have hinne : inBid ≠ gw.gzBid := (gw_owned_other_ne hnd0 (b := inBid) (by simp [hin])).2.1
    have hinno : gw.out? ≠ some inBid := fun ho => by
      simp only [GzWitness.ownedList, hin, ho] at hnd0
      have h2 := (List.nodup_cons.mp hnd0).2
      have h3 := (List.nodup_append.mp h2).1
      exact (List.nodup_append.mp h3).2.2 inBid (by simp) inBid (by simp) rfl
    have hik4 := hkO inBid (by simp [hin]) hinne hinno (by rw [hib]; rfl)
    obtain ⟨oblk4, hob4, hk4, hp4, hs4, ha4⟩ := hout4 outBid outBlk hout hob
    obtain ⟨nextIn, availIn, hni, hai, hnic⟩ := hNIC inBid inBlk hin hib
    refine ⟨7247, fd, sz, want, direct, again, past, level, strategy, skip, err, xH, xPos,
      hRI (by decide) (by decide) (by decide) (by decide) hmodeF, hRI (by decide) (by decide) (by decide) (by decide) f2, hRN (by decide) (by decide) (by decide) (by decide) hszF,
      hRN (by decide) (by decide) (by decide) (by decide) f4, hRI (by decide) (by decide) (by decide) (by decide) f5,
      hRI (by decide) (by decide) (by decide) (by decide) f6, hRI (by decide) (by decide) (by decide) (by decide) f7, hRI (by decide) (by decide) (by decide) (by decide) f8,
      hRI (by decide) (by decide) (by decide) (by decide) f9, hRI (by decide) (by decide) (by decide) (by decide) f10,
      hRI (by decide) (by decide) (by decide) (by decide) f11, hxH, readIntField?_of_field_eq hGFpos f13,
      b1, b2, b3, b4, b5, b6, b7, (hbnd xPos f13).1, by simp only [Bool.false_eq_true, ↓reduceIte]; exact (hbnd xPos f13).2,
      b10, fun _ => ⟨j', hw', start, eof, hj',
        hhw', hRI (by decide) (by decide) (by decide) (by decide) j3, hRI (by decide) (by decide) (by decide) (by decide) j4, js, ⟨hj1, hj2⟩,
        fun h0 => absurd h0 (by omega), fun _ => by rcases hhw2 with e | e <;> simp [e],
        fun h1 => by rcases hhw2 with e | e <;> omega, fun he => (jeof he).imp id hAIle⟩,
      fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
    refine ⟨hdr, inBid, outBid, iw', inBlk, oblk4, hin, hout, rfl, hik4.trans hib, hik, hip, hisz,
      hial, by rw [hGS "in" (by decide) (by decide) (by decide) (by decide)]; exact hinf, hob4, hk4.trans hok, hp4.trans hop, hs4 ▸ hosz,
      ha4 ▸ hoal, by rw [hGS "out" (by decide) (by decide) (by decide) (by decide)]; exact houf, hisi, hacc, hhead, hmsgS,
      ⟨nextIn, availIn, hni, hai, hnic⟩, ?_⟩
    intro hcx'
    exact absurd hcx' (by decide)

end Zlib.Proof.GzreadDc
