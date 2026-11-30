import Zlib.Proof.Gzread.Dc.Avail
import Zlib.Proof.Gzread.Look.ResetInv

/-! # `gz_decomp` (2): the `gz_state` invariant after `inflate` (`Zlib.Proof.GzreadDcInflInv`)

Generalization of `gzr_inv_after_reset` to an `inflate` step: `next_in` / `avail_in` advance inside the
input buffer, `msg` may change to a literal, the output buffer may be written (only its metadata is
needed), and a window may be allocated. -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_owned_nodup_win {gw : GzWitness} {iw iw' : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid)
    (hwin : iw'.win? = iw.win? ∨ (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ wb ∉ gw.ownedList)) :
    ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList.Nodup := by
  rcases hwin with hw | ⟨hw0, wb, hw1, hwb⟩
  · rcases iw with ⟨st, w⟩; rcases iw' with ⟨st', w'⟩
    dsimp only at hstid hw; subst hstid hw
    rw [← hst]; exact hnd
  · have e1 : ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList = gw.ownedList ++ [wb] := by
      simp [GzWitness.ownedList, GzWitness.streamOwnedList, InflateWitness.ownedList, hst, hw0, hw1, hstid]
    rw [e1]
    exact List.nodup_append.mpr ⟨hnd, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun he => hwb (he ▸ ha)⟩

theorem gzd_junk_range {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ j, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, _⟩
  rw [hmd] at r1; cases r1
  obtain ⟨j, _, _, _, hj, _, _, _, _, hjr, _⟩ := H rfl
  exact ⟨j, hj, hjr⟩

/-- The `gz_state` invariant after an `inflate` step on `state->strm`. -/
theorem gzd_inv_after_inflate {tags : TypeEnv} {gEnv : Env} {m m4 : Mem} {gw : GzWitness}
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
    (hGS : ∀ fld, fld ≠ "strm" → fld ≠ "junk" →
      readField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hjunk : ∃ j, readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1)
    (hGF : ∀ fld, readField? tags m4 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" fld)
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
    GzStateInvBase false true true tags gEnv m4 { gw with stream? := some (.inl iw') } := by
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
  have hRI : ∀ {fld z}, fld ≠ "strm" → fld ≠ "junk" →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf hf2 h => readIntField?_of_field_eq (hGS _ hf hf2) h
  have hRN : ∀ {fld z}, fld ≠ "strm" → fld ≠ "junk" →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags m4 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf hf2 h => readNatField?_of_field_eq (hGS _ hf hf2) h
  refine ⟨hnd', ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
    ⟨plen, hpb.congr_blocks hpa, strlenAt_congr_block hpa hps,
      by rw [hGS "path" (by decide) (by decide)]; exact hpf⟩, ?_, ?_⟩
  · cases hmw : gw.msg? with
    | none =>
      dsimp only; rw [hmw] at hmsg
      rw [hGS "msg" (by decide) (by decide)]; exact hmsg
    | some mb =>
      dsimp only; rw [hmw] at hmsg
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      have hmbne : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd0; exact (List.nodup_cons.mp hnd0).1 (by simp)
      have hmbno : gw.out? ≠ some mb := fun ho => gzd_msg_ne_out hnd0 hmw ho
      have hmb := hkO mb (by simp [hmw]) hmbne hmbno (by obtain ⟨blk, hb, _⟩ := hm_blk; rw [hb]; rfl)
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide) (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    rw [hszF] at f3; cases f3
    rw [hmodeF] at f1; cases f1
    rw [hX0] at f12; cases f12
    obtain ⟨_, how, start, eof, _, j2, j3, j4, js, _, jh0, jh1, jhow, jeof⟩ := hmr rfl
    obtain ⟨j', hj', hj1, hj2⟩ := hjunk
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
    refine ⟨7247, fd, sz, want, direct, again, past, level, strategy, skip, err, 0, xPos,
      hRI (by decide) (by decide) hmodeF, hRI (by decide) (by decide) f2, hRN (by decide) (by decide) hszF,
      hRN (by decide) (by decide) f4, hRI (by decide) (by decide) f5,
      hRI (by decide) (by decide) f6, hRI (by decide) (by decide) f7, hRI (by decide) (by decide) f8,
      hRI (by decide) (by decide) f9, hRI (by decide) (by decide) f10,
      hRI (by decide) (by decide) f11, readNatField?_of_field_eq (hGF _) hX0, readIntField?_of_field_eq (hGF _) f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, fun _ => ⟨j', how, start, eof, hj',
        hRI (by decide) (by decide) j2, hRI (by decide) (by decide) j3, hRI (by decide) (by decide) j4, js, ⟨hj1, hj2⟩,
        jh0, jh1,
        fun h1 => hAIle (jhow h1), fun he => (jeof he).imp id hAIle⟩,
      fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
    refine ⟨hdr, inBid, outBid, iw', inBlk, oblk4, hin, hout, rfl, hik4.trans hib, hik, hip, hisz,
      hial, by rw [hGS "in" (by decide) (by decide)]; exact hinf, hob4, hk4.trans hok, hp4.trans hop, hs4 ▸ hosz,
      ha4 ▸ hoal, by rw [hGS "out" (by decide) (by decide)]; exact houf, hisi, hacc, hhead, hmsgS,
      ⟨nextIn, availIn, hni, hai, hnic⟩, ?_⟩
    intro hcx'
    exact ⟨(hcx hcx').1, Or.inl rfl⟩

end Zlib.Proof.GzreadDc
