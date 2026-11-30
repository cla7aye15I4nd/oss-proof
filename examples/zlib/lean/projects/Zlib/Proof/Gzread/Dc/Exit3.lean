import Zlib.Proof.Gzread.Dc.Exit2

/-! # `gz_decomp` (4): the exit state across the `junk = 0` store (`Zlib.Proof.GzreadDcExit3`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_exitSt_junk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout : Nat} {m3 : Mem}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout)
    (hj0 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "junk" = some 0)
    (hmut : MemMutRange m2 m3 gw.gzBid 68 72) :
    GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m3 os2 gw2 aout ∧
      (∀ fld, readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
      (∀ {fld}, fld ≠ "junk" → readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld) := by
  obtain ⟨S2, F2, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩ := hS
  have hg2 : gw2.gzBid = gw.gzBid := F2.1.2.2.1
  obtain ⟨sz, hsz0, hsz8⟩ := hE.2.1
  have hgzown : gw2.gzBid ∈ gw2.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gzb, hgzb, _⟩ := S2.2.1.2.1
  have hne : gw2.gzBid ≠ os2.errnoBlk := by rw [S2.1.2.2.errnoBlkEq]; exact (S2.2.2.2.1 _ hgzown).2
  rw [← hg2] at hmut hj0
  have hj : readIntField? prog.tags m3 (.ptr gw2.gzBid 0) "gz_state" "junk" = some 0 := hj0
  obtain ⟨P3, F3⟩ := gzd_stepPre_junk h S2 (by rw [hg2, hsz]; exact hsz0) (by omega) (by rw [hg2]; exact hhave) hmut hj
  have hZS := gzd_junk_zs h hmut hgzb hne
  have hGS := fun {fld : String} (hf : fld ≠ "junk") => gzd_junk_gs h hmut hgzb hne hf
  have hGF := gzd_junk_gf h hmut hgzb hne
  rw [hg2] at hZS hGS hGF
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  have hkb : m3.blocks ob = m2.blocks ob := hmut.2.1 ob (fun e => hdj (Or.inl e))
  refine ⟨⟨P3, gzd_stepPost_mono (fun b hb => by rcases hb with hb | hb; exact hb; exact hb.elim)
      (gzd_stepPost_trans hown F2 F3),
    (gzd_readNat_congr (hZS "avail_out")).trans hao, hle, (hZS "next_out").trans hno, ?_,
    gzd_por_congr hkb hpor, hdj,
    (gzd_readNat_congr (hGS (by decide))).trans hsz,
    (gzd_readNat_congr (hGF "have")).trans hhave, (gzd_readInt_congr (hGF "pos")).trans hpos,
    (gzd_readInt_congr (hGS (by decide))).trans hskip, hout, hin, hb1, hb2⟩, hZS, fun hf => hGS hf⟩
  rcases hrd with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (gzd_readable_congr hkb h0)

end Zlib.Proof.GzreadDc
