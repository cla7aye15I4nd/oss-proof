import Zlib.Proof.Gzread.WitnessUnique
import Zlib.Proof.Gzread.Look.InvS0

/-! # `gz_state` invariant after `inflateReset; how = GZIP; junk = …; direct = 0;`
(`Zlib.Proof.GzreadLookResetInv`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_ownedList_reset_nodup {gw : GzWitness} {iw iw' : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid) (hwin : iw'.win? = iw.win? ∨ iw'.win? = none) :
    ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList.Nodup := by
  rcases iw with ⟨st, w⟩; rcases iw' with ⟨st', w'⟩
  dsimp only at hstid hwin; subst hstid
  rcases hwin with rfl | rfl
  · rw [← hst]; exact hnd
  · simp only [GzWitness.ownedList, GzWitness.streamOwnedList, InflateWitness.ownedList, hst, Option.toList_none] at hnd ⊢
    refine hnd.sublist ?_
    simp only [List.cons_append, List.append_assoc]
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.append_left (List.Sublist.append_left
      (List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _) _) _))

theorem gzr_notin_stream {gw : GzWitness} {iw : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hst : gw.stream? = some (.inl iw)) {b : BlockId}
    (hb : b ∈ gw.gzBid :: gw.pathBid :: gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList) : b ∉ iw.ownedList := by
  intro hi
  simp only [GzWitness.ownedList, hst, GzWitness.streamOwnedList] at hnd
  have hd := (List.nodup_append.mp hnd).2.2
  first | exact hd hb hi | exact hd b hb b hi rfl

/-- The `gz_state` invariant after `inflateReset(strm); how = GZIP; junk = …; direct = 0;`. -/
theorem gzr_inv_after_reset {tP : Bool} {tags : TypeEnv} {gEnv : Env} {m m4 : Mem} {gw : GzWitness}
    {iw iw' : InflateWitness} {sz : Nat}
    (h : GzStateInvBase tP true true tags gEnv m gw)
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid) (hwin : iw'.win? = iw.win? ∨ iw'.win? = none)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ∉ iw.ownedList → (m.blocks b).isSome = true →
      m4.blocks b = m.blocks b)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m4.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hGS : ∀ fld, fld ≠ "direct" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "strm" →
      readField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hGF : ∀ fld, readField? tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hNI : readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "next_in" =
      readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in")
    (hAI : readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in")
    (hdir : readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0)
    (hhow : readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "how" = some 2)
    (hjunk : ∃ j, readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1)
    (hisi : InflateStateInv tags gEnv m4 (.ptr gw.gzBid 136) iw')
    (hacc : StreamAccumulatorsInit tags m4 (.ptr gw.gzBid 136))
    (hhead : readField? tags m4 (.ptr iw'.stBid 0) "inflate_state" "head" = some .null)
    (hmsgS : readField? tags m4 (.ptr gw.gzBid 136) "z_stream_s" "msg" = some .null) :
    GzStateInvBase tP true true tags gEnv m4 { gw with stream? := some (.inl iw') } := by
  have hnd' := gzr_ownedList_reset_nodup h.1 hst hstid hwin
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hkO : ∀ b, b ∈ gw.gzBid :: gw.pathBid :: gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList → b ≠ gw.gzBid →
      (m.blocks b).isSome = true → m4.blocks b = m.blocks b :=
    fun b hb hne hs => hkeep b (by simp only [GzWitness.ownedList]; exact List.mem_append_left _ hb) hne
      (gzr_notin_stream hnd0 hst hb) hs
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, hmsg, hrest⟩
  have hpa := hkO gw.pathBid (by simp) hpa_ne (by obtain ⟨blk, hb, _⟩ := hpb; rw [hb]; rfl)
  have hRI : ∀ {fld z}, (fld ≠ "direct" ∧ fld ≠ "junk" ∧ fld ≠ "how" ∧ fld ≠ "strm") →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
  have hRN : ∀ {fld z}, (fld ≠ "direct" ∧ fld ≠ "junk" ∧ fld ≠ "how" ∧ fld ≠ "strm") →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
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
      have hmb := hkO mb (by simp [hmw]) hmbne (by obtain ⟨blk, hb, _⟩ := hm_blk; rw [hb]; rfl)
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    rw [hszF] at f3; cases f3
    rw [hmodeF] at f1; cases f1
    obtain ⟨_, _, _, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr rfl
    obtain ⟨j', hj', hj1, hj2⟩ := hjunk
    obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout, hst0, hib, hik, hip, hisz, hial, hinf,
      hob, hok, hop, hosz, hoal, houf, _, _, _, _, ⟨nextIn, availIn, hni, hai, hnic⟩, hcx⟩ := hread ⟨hpos, rfl⟩
    rw [hst] at hst0; cases hst0
    have hinne : inBid ≠ gw.gzBid := (gw_owned_other_ne hnd0 (b := inBid) (by simp [hin])).2.1
    have houtne : outBid ≠ gw.gzBid := (gw_owned_other_ne hnd0 (b := outBid) (by simp [hout])).2.1
    have hik4 := hkO inBid (by simp [hin]) hinne (by rw [hib]; rfl)
    have hok4 := hkO outBid (by simp [hout]) houtne (by rw [hob]; rfl)
    refine ⟨7247, fd, sz, want, 0, again, past, level, strategy, skip, err, xHave, xPos,
      hRI (by decide) hmodeF, hRI (by decide) f2, hRN (by decide) hszF, hRN (by decide) f4, hdir, hRI (by decide) f6,
      hRI (by decide) f7, hRI (by decide) f8, hRI (by decide) f9, hRI (by decide) f10, hRI (by decide) f11,
      readNatField?_of_field_eq (hGF _) f12, readIntField?_of_field_eq (hGF _) f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun _ => ⟨j', 2, _, eof, hj', hhow, hRI (by decide) j3,
        hRI (by decide) j4, js, ⟨hj1, hj2⟩, fun h0 => absurd h0 (by omega), fun _ => Or.inr (Or.inr rfl),
        fun h2 => absurd h2 (by decide), fun he => (jeof he).imp id (readNatField?_of_field_eq hAI)⟩,
      fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
    refine ⟨⟨by decide, by decide⟩, inBid, outBid, iw', inBlk, outBlk, hin, hout, rfl, hik4.trans hib, hik, hip, hisz,
      hial, by rw [hGS "in" (by decide) (by decide) (by decide) (by decide)]; exact hinf, hok4.trans hob, hok, hop, hosz,
      hoal, by rw [hGS "out" (by decide) (by decide) (by decide) (by decide)]; exact houf, hisi, hacc, hhead,
      ⟨.null, hmsgS, Or.inl rfl⟩, ⟨nextIn, availIn, by rw [hNI]; exact hni, readNatField?_of_field_eq hAI hai, ?_⟩, ?_⟩
    · rcases hnic with ⟨h0, hn⟩ | ⟨o, ho, hoa, hby⟩
      · exact Or.inl ⟨h0, hn⟩
      · exact Or.inr ⟨o, ho, hoa, hby⟩
    · intro hcx'
      obtain ⟨c1, c2⟩ := hcx hcx'
      refine ⟨c1, ?_⟩
      rcases c2 with c2 | ⟨xOff, hx1, hx2, hx3⟩
      · exact Or.inl c2
      · exact Or.inr ⟨xOff, by rw [hGF "next"]; exact hx1, hx2, hx3⟩

end Zlib.Proof.Gzread
