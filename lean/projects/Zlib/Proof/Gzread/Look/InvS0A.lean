import Zlib.Proof.Gzread.Avail.OStep

/-! # `gz_state` invariant across `gz_state`-block stores while `size == 0`
(`Zlib.Proof.GzreadLookInvS0A`)

Variant: only existing blocks other than `gz_state` are kept, `size` is re-stored as `0`, and of the
`z_stream` fields only `avail_in` is kept.

Transfer lemma for the `size = 0` states of `gz_look` (after `state->in` / `state->out` stores and
the frees on the failure path): with `size = 0` the invariant does not read `in` / `out`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem GzStateInvBase.gzr_of_gzMut_size0A {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {gw : GzWitness}
    (hpres : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → (m1.blocks b).isSome = true → m2.blocks b = m1.blocks b)
    (hgzm : ∀ blk, m1.blocks gw.gzBid = some blk → ∃ blk', m2.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hGS : ∀ fld, fld ≠ "in" → fld ≠ "out" → fld ≠ "strm" → fld ≠ "size" →
      readField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld)
    (hGF : ∀ fld, readField? tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m1 (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hAI : readField? tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      readField? tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in")
    (hs2 : readNatField? tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hs0 : readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (h : GzStateInvBase tP cX cI tags gEnv m1 gw) :
    GzStateInvBase tP cX cI tags gEnv m2 gw := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hRI : ∀ {fld z}, (fld ≠ "in" ∧ fld ≠ "out" ∧ fld ≠ "strm" ∧ fld ≠ "size") → readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
  have hRN : ∀ {fld z}, (fld ≠ "in" ∧ fld ≠ "out" ∧ fld ≠ "strm" ∧ fld ≠ "size") → readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
  obtain ⟨g2, hg2, hmeta⟩ := hgzm gzb hgzb
  rcases h with ⟨hnodup, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, hrest⟩
  have hpa := hpres _ (by simp [GzWitness.ownedList]) hpa_ne (by obtain ⟨blk, hb, _⟩ := hp_blk; rw [hb]; rfl)
  refine ⟨hnodup, ⟨g2, hg2, hmeta.2.2.2.1.trans hgzk, hmeta.2.2.1.trans hgzp, hmeta.1.symm ▸ hgzs,
    hmeta.2.1.symm ▸ hgza⟩, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str, ?_⟩, ?_, ?_⟩
  · rw [hGS "path" (by decide) (by decide) (by decide) (by decide)]; exact hp_fld
  · cases hmw : gw.msg? with
    | none =>
      rw [hmw] at hmsg
      rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      have hmbne : mb ≠ gw.gzBid := fun he => by
        subst he; simp only [GzWitness.ownedList, hmw] at hnd0; exact (List.nodup_cons.mp hnd0).1 (by simp)
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      have hmb := hpres mb (by simp [GzWitness.ownedList, hmw]) hmbne (by obtain ⟨blk, hb, _⟩ := hm_blk; rw [hb]; rfl)
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    have hsz : size = 0 := by rw [hs0] at f3; cases f3; rfl
    refine ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos, hRI (by decide) f1, hRI (by decide) f2, (by rw [hsz]; exact hs2),
      hRN (by decide) f4, hRI (by decide) f5, hRI (by decide) f6, hRI (by decide) f7, hRI (by decide) f8,
      hRI (by decide) f9, hRI (by decide) f10, hRI (by decide) f11, readNatField?_of_field_eq (hGF _) f12,
      readIntField?_of_field_eq (hGF _) f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, ?_, ?_, fun hr => absurd hr.1 (by omega),
      fun hw => absurd hw.1 (by omega)⟩
    · intro h7
      obtain ⟨junk, how, start, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr h7
      exact ⟨junk, how, start, eof, hRI (by decide) j1, hRI (by decide) j2, hRI (by decide) j3, hRI (by decide) j4,
        js, jj, jh0, jh1, fun hh => readNatField?_of_field_eq hAI (jhow hh),
        fun he => (jeof he).imp id (readNatField?_of_field_eq hAI)⟩
    · intro hw
      obtain ⟨r, hr⟩ := hmw hw
      exact ⟨r, hRI (by decide) hr⟩
    · intro h0
      obtain ⟨a1, a2, a3, a4, a5, hav, a7, a8⟩ := hsz0 h0
      exact ⟨a1, a2, a3, a4, a5, readNatField?_of_field_eq hAI hav, a7, a8⟩

end Zlib.Proof
