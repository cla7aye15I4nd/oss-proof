import Zlib.Proof.Gzread.Look.CopyInv

/-! # `gz_state` invariant after the successful `size == 0` initialisation of `gz_look`
(`in`/`out` buffers, `size = want`, a fresh inflate stream) (`Zlib.Proof.GzreadLookInitInv`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The witness after the initialisation. -/
abbrev gzrInitW (gw : GzWitness) (ib ob : BlockId) (iw : InflateWitness) : GzWitness :=
  { gw with in? := some ib, out? := some ob, stream? := some (.inl iw) }

theorem gzr_inv_after_init {tP : Bool} {tags : TypeEnv} {gEnv : Env} {m mF : Mem} {gw : GzWitness}
    {ib ob : BlockId} {iw : InflateWitness} {ibk obk : Block} {w : Nat}
    (h : GzStateInvBase false true true tags gEnv m gw)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz0 : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hwant : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "want" = some w)
    (hnd1 : (gzrInitW gw ib ob iw).ownedList.Nodup)
    (hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → mF.blocks b = m.blocks b)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hib : mF.blocks ib = some ibk) (hibk : ibk.kind = .heap) (hibp : ibk.perm = .rw) (hibs : w ≤ ibk.size)
    (hiba : 1 ≤ ibk.align)
    (hob : mF.blocks ob = some obk) (hobk : obk.kind = .heap) (hobp : obk.perm = .rw) (hobs : 2 * w ≤ obk.size)
    (hoba : 1 ≤ obk.align)
    (hGS : ∀ fld, fld ≠ "in" → fld ≠ "out" → fld ≠ "size" → fld ≠ "strm" →
      readField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hGF : ∀ fld, readField? tags mF (.ptr gw.gzBid 0) "gzFile_s" fld = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hinF : readField? tags mF (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (houtF : readField? tags mF (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0))
    (hszF : readNatField? tags mF (.ptr gw.gzBid 0) "gz_state" "size" = some w)
    (hni : readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some .null)
    (hAI : readNatField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hzmsg : readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "msg" = some .null)
    (hisi : InflateStateInv tags gEnv mF (.ptr gw.gzBid 136) iw)
    (hacc : StreamAccumulatorsInit tags mF (.ptr gw.gzBid 136))
    (hhead : readField? tags mF (.ptr iw.stBid 0) "inflate_state" "head" = some .null) :
    GzStateInvBase tP true true tags gEnv mF (gzrInitW gw ib ob iw) := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, hmsg, hrest⟩
  have hpa := hkeep gw.pathBid (by simp [GzWitness.ownedList]) hpa_ne
  have hRI : ∀ {fld z}, (fld ≠ "in" ∧ fld ≠ "out" ∧ fld ≠ "size" ∧ fld ≠ "strm") →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
  have hRN : ∀ {fld z}, (fld ≠ "in" ∧ fld ≠ "out" ∧ fld ≠ "size" ∧ fld ≠ "strm") →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) h
  refine ⟨hnd1, ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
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
      have hmb := hkeep mb (by simp [GzWitness.ownedList, hmw]) hmbne
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [hGS "msg" (by decide) (by decide) (by decide) (by decide)]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0c, hread, hwrite⟩
    rw [hsz0] at f3; cases f3
    rw [hmodeF] at f1; cases f1
    rw [hwant] at f4; cases f4
    obtain ⟨hin0, hout0, hst0, hxh, hag, _, hdir, _⟩ := hsz0c rfl
    subst hxh
    obtain ⟨junk, how, start, eof, j1, j2, j3, j4, js, jj, jh0, _, _, _⟩ := hmr rfl
    have hhow0 := jh0 rfl
    subst hhow0
    refine ⟨7247, fd, w, w, direct, again, past, level, strategy, skip, err, 0, xPos,
      hRI (by decide) hmodeF, hRI (by decide) f2, hszF, hRN (by decide) hwant, hRI (by decide) f5, hRI (by decide) f6,
      hRI (by decide) f7, hRI (by decide) f8, hRI (by decide) f9, hRI (by decide) f10, hRI (by decide) f11,
      readNatField?_of_field_eq (hGF _) f12, readIntField?_of_field_eq (hGF _) f13,
      b1, b2, b3, b4, Or.inr rfl, b6, b7, b8, ?_, b10,
      fun _ => ⟨junk, 0, start, eof, hRI (by decide) j1, hRI (by decide) j2, hRI (by decide) j3, hRI (by decide) j4,
        js, jj, fun _ => rfl, fun _ => Or.inl rfl, fun h1 => absurd h1 (by decide), fun _ => Or.inr hAI⟩,
      fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
    · cases tP
      · exact b9
      · show xPos + ((0 : Nat) : Int) ≤ 2 ^ 63 - 1; omega
    · refine ⟨hdir rfl, ib, ob, iw, ibk, obk, rfl, rfl, rfl, hib, hibk, hibp, hibs, hiba, hinF, hob, hobk, hobp, hobs,
        hoba, houtF, hisi, hacc, hhead, ⟨.null, hzmsg, Or.inl rfl⟩, ⟨.null, 0, hni, hAI, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        fun _ => ⟨by omega, Or.inl rfl⟩⟩

end Zlib.Proof.Gzread
