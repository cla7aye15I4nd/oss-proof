import Zlib.Proof.Gzread.Look.CopyInv

/-! # `gz_state` invariant after the `gzungetc` stores
(`x.have = h'; x.next = out + xOff; x.next[0] = c; x.pos = pos'; past = 0;`) (`Zlib.Proof.GzreadPubUngetcInv`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_inv_after_unget {tags : TypeEnv} {gEnv : Env} {m mF : Mem} {gw : GzWitness}
    {ob : BlockId} {sz r xOff : Nat} {xPos' pv : Int}
    (h : GzStateInv tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hout : gw.out? = some ob)
    (hkeep : ∀ b, b ≠ gw.gzBid → b ≠ ob → mF.blocks b = m.blocks b)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', mF.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes (xOff + j) = .byte u)
    (hGS : ∀ fld, fld ≠ "x" → fld ≠ "past" →
      readField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hpast : readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" "past" = some pv)
    (hnext : readField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)))
    (hhave : readNatField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "have" = some r)
    (hposF : readIntField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos')
    (hsum : ∀ x hv, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x →
      readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv → xPos' ≤ x ∧ xPos' + (r : Int) = x + hv)
    (hZS : ∀ fld, readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" fld = readField? tags m (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hr : xOff + r ≤ 2 * sz) :
    GzStateInv tags gEnv mF gw := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hpa_ob : gw.pathBid ≠ ob := gzr_ne_out_pre hnd0 hout (by simp)
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, hmsg, hrest⟩
  have hpa := hkeep gw.pathBid hpa_ne hpa_ob
  have hRI : ∀ {fld z}, (fld ≠ "x" ∧ fld ≠ "past") →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf.1 hf.2) h
  have hRN : ∀ {fld z}, (fld ≠ "x" ∧ fld ≠ "past") →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf.1 hf.2) h
  refine ⟨hnd0, ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
    ⟨plen, hpb.congr_blocks hpa, strlenAt_congr_block hpa hps,
      by rw [hGS "path" (by decide) (by decide)]; exact hpf⟩, ?_, ?_⟩
  · cases hm : gw.msg? with
    | none => rw [hm] at hmsg; rw [hGS "msg" (by decide) (by decide)]; exact hmsg
    | some mb =>
      rw [hm] at hmsg
      obtain ⟨mlen, hmb, hms, hmf⟩ := hmsg
      have hgm : mb ≠ gw.gzBid := fun he => by
        simp only [GzWitness.ownedList, hm, he] at hnd0
        exact (List.nodup_cons.mp hnd0).1 (by simp)
      have hom : mb ≠ ob := fun he => gzr_ne_msg_tail hnd0 hm (b := ob) (by simp [hout]) he.symm
      have hk := hkeep mb hgm hom
      exact ⟨mlen, hmb.congr_blocks hk, strlenAt_congr_block hk hms, by rw [hGS "msg" (by decide) (by decide)]; exact hmf⟩
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  obtain ⟨hle, hsm⟩ := hsum xPos xHave f13 f12
  obtain ⟨junk, how, start, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr rfl
  obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout', hst0, hib, hik, hip, hisz, hial, hinf,
    hob, hok, hop, hosz, hoal, houf, hisi, hacc, hhead, ⟨smsg, hsmg, hsmc⟩, ⟨nextIn, availIn, hni, hai, hnic⟩, hcx⟩ :=
    hread ⟨hpos, rfl⟩
  rw [hout] at hout'; cases hout'
  have hinS : inBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hin]
  have hin_ne := gw_owned_other_ne hnd0 hinS
  have hin_ob : inBid ≠ ob := gzr_ne_out_pre hnd0 hout (by simp [hin])
  have hik4 := hkeep inBid hin_ne.2.1 hin_ob
  obtain ⟨outBlk', hob', hom, hoby⟩ := hobm outBlk hob
  have hstk : ∀ b, b ∈ iw0.ownedList → mF.blocks b = m.blocks b := fun b hb => by
    have hbS : b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by
      simp only [List.mem_append, hst0, GzWitness.streamOwnedList]; exact Or.inr hb
    have hS2 : b ∈ GzWitness.streamOwnedList gw.stream? := by rw [hst0]; exact hb
    have hb' := gw_owned_other_ne hnd0 hbS
    exact hkeep b hb'.2.1 (gzr_ne_out_stream hnd0 hout hS2)
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → mF.blocks b = m.blocks b :=
    fun b blk hb hk _ => by
      refine hkeep b (fun he => ?_) (fun he => ?_)
      · subst he; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk
      · subst he; rw [hob] at hb; cases hb; rw [hok] at hk; cases hk
  refine ⟨7247, fd, sz, want, direct, again, pv, level, strategy, skip, err, r, xPos',
    hRI (by decide) hmodeF, hRI (by decide) f2, hRN (by decide) hszF, hRN (by decide) f4, hRI (by decide) f5,
    hRI (by decide) f6, hpast, hRI (by decide) f8, hRI (by decide) f9, hRI (by decide) f10, hRI (by decide) f11, hhave,
    hposF, b1, b2, b3, b4, b5, b6, by omega, by omega, ?_, fun h => absurd h (by decide), fun _ => ?_,
    fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
  · show xPos' + (r : Int) ≤ 2 ^ 63 - 1; have : xPos + (xHave : Int) ≤ 2 ^ 63 - 1 := b9; omega
  · exact ⟨junk, how, start, eof, hRI (by decide) j1, hRI (by decide) j2, hRI (by decide) j3, hRI (by decide) j4, js, jj,
      jh0, jh1, fun h1 => readNatField?_of_field_eq (hZS _) (jhow h1),
      fun he => (jeof he).imp id (readNatField?_of_field_eq (hZS _))⟩
  refine ⟨hdr, inBid, ob, iw0, inBlk, outBlk', hin, hout, hst0, hik4.trans hib, hik, hip, hisz, hial,
    by rw [hGS "in" (by decide) (by decide)]; exact hinf,
    hob', hom.2.2.2.1.trans hok, hom.2.2.1.trans hop, hom.1.symm ▸ hosz, hom.2.1.symm ▸ hoal,
    by rw [hGS "out" (by decide) (by decide)]; exact houf,
    InflateStateInv.congr_blocks rfl hstk ⟨hZS "state", hZS "zalloc", hZS "zfree", hZS "opaque"⟩
      (fun b blk hb hk hp => hroG b blk hb hk hp) hisi, ?_,
    (readField?_congr_block tags (hstk iw0.stBid (by simp [InflateWitness.ownedList]))).trans hhead,
    ⟨smsg, (hZS "msg").trans hsmg, hsmc.imp id (fun ⟨mb, mblk, e, hb, hk, hp, mlen, hs⟩ =>
      have hm := hroG mb mblk hb hk hp; ⟨mb, mblk, e, hm.trans hb, hk, hp, mlen, strlenAt_congr_block hm hs⟩)⟩,
    ⟨nextIn, availIn, (hZS "next_in").trans hni, readNatField?_of_field_eq (hZS _) hai, hnic⟩,
    fun _ => ⟨by omega, Or.inr ⟨xOff, hnext, hr, hoby⟩⟩⟩
  obtain ⟨⟨t1, e1⟩, ⟨t2, e2⟩, ⟨t3, e3⟩, ⟨t4, e4⟩⟩ := hacc
  exact ⟨⟨t1, readNatField?_of_field_eq (hZS _) e1⟩, ⟨t2, readNatField?_of_field_eq (hZS _) e2⟩,
    ⟨t3, readNatField?_of_field_eq (hZS _) e3⟩, ⟨t4, readIntField?_of_field_eq (hZS _) e4⟩⟩

end Zlib.Proof.GzreadPub
