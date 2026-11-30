import Zlib.Proof.Gzread.Avail.Wire

/-! # `gz_avail`: the handle precondition after the copy (`Zlib.Proof.GzreadAvailOStep`)

`GzStateInvBase.congr_inbuf`: a copy of `GzStateInvBase.congr_blocks` in which the `in` buffer may
change, as long as its metadata is kept and concrete bytes stay concrete (read mode). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem InflateWitness.mem_ownedList_of_streamOwned' {iw : InflateWitness}
    (b : BlockId) (hb : b ∈ iw.ownedList) :
    b ∈ GzWitness.streamOwnedList (some (.inl iw)) := hb

theorem gw_in_not_mem {gw : GzWitness} {ib : BlockId} (hnd : gw.ownedList.Nodup) (hib : gw.in? = some ib) :
    ib ∉ ({ gw with in? := none } : GzWitness).ownedList := by
  have hp : gw.ownedList.Perm (ib :: ({ gw with in? := none } : GzWitness).ownedList) := by
    simp only [GzWitness.ownedList, hib, Option.toList_some, Option.toList_none, List.append_nil, List.append_assoc,
      List.cons_append]
    exact (((List.perm_middle).cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  exact (List.nodup_cons.mp (hp.nodup_iff.mp hnd)).1

theorem GzStateInvBase.congr_inbuf {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {gw : GzWitness}
    {ib : BlockId} (hib : gw.in? = some ib)
    (hpres' : ∀ b, b ∈ gw.ownedList → b ≠ ib → m2.blocks b = m1.blocks b)
    (hinb : ∀ blk1, m1.blocks ib = some blk1 → ∃ blk2, m2.blocks ib = some blk2 ∧ blk2.kind = blk1.kind ∧
      blk2.perm = blk1.perm ∧ blk2.size = blk1.size ∧ blk2.align = blk1.align ∧
      ∀ i, (∃ u : UInt8, blk1.bytes i = .byte u) → ∃ u : UInt8, blk2.bytes i = .byte u)
    (hm7 : readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hroG : ∀ b blk, m1.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m2.blocks b = m1.blocks b)
    (h : GzStateInvBase tP cX cI tags gEnv m1 gw) :
    GzStateInvBase tP cX cI tags gEnv m2 gw := by
  have hnd0 := h.1
  have hpres : ∀ b, b ∈ gw.ownedList → b ≠ ib → m2.blocks b = m1.blocks b := hpres'
  have hne_of : ∀ b, b ∈ ({ gw with in? := none } : GzWitness).ownedList → b ≠ ib := fun b hb hbe => by
    subst hbe; exact gw_in_not_mem hnd0 hib hb
  have hgz : m2.blocks gw.gzBid = m1.blocks gw.gzBid :=
    hpres gw.gzBid (by simp [GzWitness.ownedList]) (hne_of _ (by simp [GzWitness.ownedList]))
  have hpa : m2.blocks gw.pathBid = m1.blocks gw.pathBid :=
    hpres gw.pathBid (by simp [GzWitness.ownedList]) (hne_of _ (by simp [GzWitness.ownedList]))
  rcases h with ⟨hnodup, hgz_blk, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, hrest⟩
  refine ⟨hnodup, hgz_blk.congr_blocks hgz, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str, ?_⟩, ?_, ?_⟩
  · rw [readField?_congr_block tags hgz]; exact hp_fld
  · cases hmw : gw.msg? with
    | none =>
      rw [hmw] at hmsg
      rw [readField?_congr_block tags hgz]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      have hmb : m2.blocks mb = m1.blocks mb := hpres mb (by simp [GzWitness.ownedList, hmw]) (hne_of _ (by simp [GzWitness.ownedList, hmw]))
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [readField?_congr_block tags hgz]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    refine ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp only [readIntField?_congr_block tags hgz, readNatField?_congr_block tags hgz]; assumption)
    · intro hr
      rcases hread hr with ⟨d1, inBid, outBid, iw, inBlk, outBlk,
        hinw, houtw, hstrw, hin_b, hin_k, hin_p, hin_sz, hin_al, hin_f,
        hout_b, hout_k, hout_p, hout_sz, hout_al, hout_f, hinf, hacc, hhd, hsm, hnin, hrx⟩
      rw [hib] at hinw; cases hinw
      obtain ⟨inBlk2, hb2, hk2, hp2, hs2, ha2, hby2⟩ := hinb inBlk hin_b
      have hout_eq : m2.blocks outBid = m1.blocks outBid :=
        hpres outBid (by simp [GzWitness.ownedList, houtw]) (hne_of _ (by simp [GzWitness.ownedList, houtw]))
      have hst_eq : m2.blocks iw.stBid = m1.blocks iw.stBid := by
        apply hpres
        · simp only [GzWitness.ownedList, hstrw, List.mem_append]
          exact Or.inr (InflateWitness.mem_ownedList_of_streamOwned' iw.stBid
            (by simp [InflateWitness.ownedList]))
        · exact hne_of _ (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, InflateWitness.ownedList])
      refine ⟨d1, ib, outBid, iw, inBlk2, outBlk, hib, houtw, hstrw,
        hb2, hk2 ▸ hin_k, hp2 ▸ hin_p, hs2 ▸ hin_sz, ha2 ▸ hin_al, ?_,
        hout_eq ▸ hout_b, hout_k, hout_p, hout_sz, hout_al, ?_, ?_, hacc.congr_block hgz, ?_, ?_, ?_, ?_⟩
      · rw [readField?_congr_block tags hgz]; exact hin_f
      · rw [readField?_congr_block tags hgz]; exact hout_f
      · refine hinf.congr_blocks rfl ?_ ?_ hroG
        · intro b hb
          apply hpres
          · simp only [GzWitness.ownedList, hstrw, List.mem_append]
            exact Or.inr hb
          · exact hne_of _ (by simp [GzWitness.ownedList, hstrw, GzWitness.streamOwnedList, hb])
        · exact ⟨readField?_congr_block tags hgz, readField?_congr_block tags hgz,
            readField?_congr_block tags hgz, readField?_congr_block tags hgz⟩
      · rw [readField?_congr_block tags hst_eq]; exact hhd
      · rcases hsm with ⟨smsg, hsmsg, hsmsg_p⟩
        refine ⟨smsg, by rw [readField?_congr_block tags hgz]; exact hsmsg, ?_⟩
        rcases hsmsg_p with rfl | ⟨mb, mblk, rfl, hm_mb, hmk, hmp, mlen, hml⟩
        · exact Or.inl rfl
        · have heqm := hroG mb mblk hm_mb hmk hmp
          exact Or.inr ⟨mb, mblk, rfl, heqm.symm ▸ hm_mb, hmk, hmp, mlen,
            strlenAt_congr_block heqm hml⟩
      · rcases hnin with ⟨ni, avi, hni, havi, hc⟩
        refine ⟨ni, avi, ?_, ?_, ?_⟩
        · rw [readField?_congr_block tags hgz]; exact hni
        · rw [readNatField?_congr_block tags hgz]; exact havi
        · rcases hc with hc | ⟨o, h1, h2, h3⟩
          · exact Or.inl hc
          · exact Or.inr ⟨o, h1, h2, fun j hj => hby2 _ (h3 j hj)⟩
      · intro hx
        rcases hrx hx with ⟨hxh1, hxh2⟩
        refine ⟨hxh1, ?_⟩
        rcases hxh2 with rfl | ⟨xo, hxn, hxo1, hxo2⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨xo, ?_, hxo1, hxo2⟩
          rw [readField?_congr_block tags hgz]; exact hxn
    · intro hw
      exfalso
      rw [hm7] at f1; cases f1; exact absurd hw.2 (by decide)


end Zlib.Proof
