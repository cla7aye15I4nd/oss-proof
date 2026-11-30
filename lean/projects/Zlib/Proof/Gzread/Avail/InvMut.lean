import Zlib.Proof.Gzread.Avail.OStep

/-! # `gz_state` invariant after storing `strm.next_in` / `strm.avail_in` (`Zlib.Proof.GzreadAvailInvMut`)

Field-level congruence for `GzStateInvBase` in read mode when only the `gz_state` block changes, all
fields except `strm.next_in` / `strm.avail_in` keep their values, and the new pair satisfies the
read-mode buffer clauses. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem iw_mem_streamOwned {iw : InflateWitness} (b : BlockId) (hb : b ∈ iw.ownedList) :
    b ∈ GzWitness.streamOwnedList (some (.inl iw)) := hb

theorem GzStateInvBase.of_strmIn {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {gw : GzWitness}
    {nI : Val} {aI : Nat}
    (hpres : ∀ b, b ≠ gw.gzBid → m2.blocks b = m1.blocks b)
    (hgzm : ∀ blk, m1.blocks gw.gzBid = some blk → ∃ blk', m2.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hGS : ∀ fld, fld ≠ "strm" →
      readField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hGF : ∀ fld, readField? tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hZS : ∀ fld, fld ≠ "next_in" → fld ≠ "avail_in" →
      readField? tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hm7 : readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hni : readField? tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nI)
    (hai : readNatField? tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some aI)
    (Csz0 : readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some 0 → aI = 0)
    (Chow : readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some 1 → aI = 0)
    (Ceof : ∀ eof again, readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "eof" = some eof →
      readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "again" = some again → eof ≠ 0 → again = 0 ∨ aI = 0)
    (Cbuf : ∀ sz inBid inBlk, readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
      gw.in? = some inBid → m1.blocks inBid = some inBlk →
      ((aI = 0 ∧ (nI = .null ∨ ∃ o ≤ sz, nI = .ptr inBid (Int64.ofNat o))) ∨
       (∃ o : Nat, nI = .ptr inBid (Int64.ofNat o) ∧ o + aI ≤ sz ∧
         ∀ j < aI, ∃ u : UInt8, inBlk.bytes (o + j) = .byte u)))
    (h : GzStateInvBase tP cX cI tags gEnv m1 gw) :
    GzStateInvBase tP cX cI tags gEnv m2 gw := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  have hroG : ∀ b blk, m1.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m2.blocks b = m1.blocks b :=
    fun b blk hb hk _ => hpres b (fun he => by subst he; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk)
  have hne_gz : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → m2.blocks b = m1.blocks b := fun b _ hb => hpres b hb
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hpa := hpres _ hpa_ne
  have hRI : ∀ {fld z}, fld ≠ "strm" → readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf) h
  have hRN : ∀ {fld z}, fld ≠ "strm" → readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf) h
  obtain ⟨g2, hg2, hmeta⟩ := hgzm gzb hgzb
  rcases h with ⟨hnodup, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, hrest⟩
  refine ⟨hnodup, ⟨g2, hg2, hmeta.2.2.2.1.trans hgzk, hmeta.2.2.1.trans hgzp, hmeta.1.symm ▸ hgzs,
    hmeta.2.1.symm ▸ hgza⟩, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str, ?_⟩, ?_, ?_⟩
  · rw [hGS "path" (by decide)]; exact hp_fld
  · cases hmw : gw.msg? with
    | none =>
      rw [hmw] at hmsg
      rw [hGS "msg" (by decide)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      have hmbne : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd0; exact (List.nodup_cons.mp hnd0).1 (by simp)
      have hmb := hpres mb hmbne
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    have hmode : mode = 7247 := by rw [hm7] at f1; cases f1; rfl
    refine ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos, hRI (by decide) f1, hRI (by decide) f2, hRN (by decide) f3,
      hRN (by decide) f4, hRI (by decide) f5, hRI (by decide) f6, hRI (by decide) f7, hRI (by decide) f8,
      hRI (by decide) f9, hRI (by decide) f10, hRI (by decide) f11, readNatField?_of_field_eq (hGF _) f12,
      readIntField?_of_field_eq (hGF _) f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, ?_, ?_, ?_, ?_⟩
    · intro h7
      obtain ⟨junk, how, start, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr h7
      refine ⟨junk, how, start, eof, hRI (by decide) j1, hRI (by decide) j2, hRI (by decide) j3, hRI (by decide) j4,
        js, jj, jh0, jh1, fun hh => ?_, fun he => ?_⟩
      · subst hh; rw [Chow j2] at hai; exact hai
      · rcases Ceof eof again j4 f6 he with h0 | h0
        · exact Or.inl h0
        · rw [h0] at hai; exact Or.inr hai
    · intro hm; exact absurd (hmode.symm.trans hm) (by decide)
    · intro h0
      obtain ⟨a1, a2, a3, a4, a5, _, a7, a8⟩ := hsz0 h0
      subst h0
      refine ⟨a1, a2, a3, a4, a5, ?_, a7, a8⟩
      rw [Csz0 f3] at hai; exact hai
    · intro hr
      rcases hread hr with ⟨d1, inBid, outBid, iw, inBlk, outBlk,
        hinw, houtw, hstrw, hin_b, hin_k, hin_p, hin_sz, hin_al, hin_f,
        hout_b, hout_k, hout_p, hout_sz, hout_al, hout_f, hinf, hacc, hhd, hsm, _, hrx⟩
      have hinne : inBid ≠ gw.gzBid := (gw_owned_other_ne hnd0 (b := inBid) (by simp [hinw])).2.1
      have houtne : outBid ≠ gw.gzBid := (gw_owned_other_ne hnd0 (b := outBid) (by simp [houtw])).2.1
      have hin_eq := hpres _ hinne
      have hout_eq := hpres _ houtne
      have hstw : ∀ b, b ∈ iw.ownedList → b ≠ gw.gzBid := fun b hb =>
        (gw_owned_other_ne hnd0 (b := b) (by simp [hstrw, iw_mem_streamOwned b hb])).2.1
      refine ⟨d1, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw,
        hin_eq ▸ hin_b, hin_k, hin_p, hin_sz, hin_al, by rw [hGS "in" (by decide)]; exact hin_f,
        hout_eq ▸ hout_b, hout_k, hout_p, hout_sz, hout_al, by rw [hGS "out" (by decide)]; exact hout_f,
        hinf.congr_blocks rfl (fun b hb => hpres b (hstw b hb))
          ⟨hZS "state" (by decide) (by decide), hZS "zalloc" (by decide) (by decide),
            hZS "zfree" (by decide) (by decide), hZS "opaque" (by decide) (by decide)⟩ hroG, ?_, ?_, ?_,
        ⟨nI, aI, hni, hai, Cbuf size inBid inBlk f3 hr.1 hinw hin_b⟩, ?_⟩
      · obtain ⟨⟨tin, htin⟩, ⟨tout, htout⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩ := hacc
        exact ⟨⟨tin, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) htin⟩,
          ⟨tout, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) htout⟩,
          ⟨ad, readNatField?_of_field_eq (hZS _ (by decide) (by decide)) had⟩,
          ⟨dt, readIntField?_of_field_eq (hZS _ (by decide) (by decide)) hdt⟩⟩
      · rw [readField?_congr_block tags (hpres _ (hstw iw.stBid (by simp [InflateWitness.ownedList])))]; exact hhd
      · rcases hsm with ⟨smsg, hsmsg, hsmsg_p⟩
        refine ⟨smsg, by rw [hZS "msg" (by decide) (by decide)]; exact hsmsg, ?_⟩
        rcases hsmsg_p with rfl | ⟨mb, mblk, rfl, hm_mb, hmk, hmp, mlen, hml⟩
        · exact Or.inl rfl
        · have heqm := hroG mb mblk hm_mb hmk hmp
          exact Or.inr ⟨mb, mblk, rfl, heqm.symm ▸ hm_mb, hmk, hmp, mlen, strlenAt_congr_block heqm hml⟩
      · intro hx
        rcases hrx hx with ⟨hxh1, hxh2⟩
        refine ⟨hxh1, ?_⟩
        rcases hxh2 with rfl | ⟨xo, hxn, hxo1, hxo2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨xo, by rw [hGF "next"]; exact hxn, hxo1, hxo2⟩
    · intro hw; exact absurd (hmode.symm.trans hw.2) (by decide)

end Zlib.Proof
