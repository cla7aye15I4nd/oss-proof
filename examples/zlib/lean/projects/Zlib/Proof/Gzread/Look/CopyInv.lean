import Zlib.Proof.Gzread.Look.CopyNe

/-! # `gz_state` invariant after the raw-copy branch of `gz_look`
(`x.next = out; memcpy; x.have = gz_room(…); [gz_error]; avail_in = 0; how = COPY;`)
(`Zlib.Proof.GzreadLookCopyInv`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `state->msg` matches the witness's message block. -/
def GzrMsgOk (tags : TypeEnv) (m : Mem) (gz : BlockId) : Option BlockId → Prop
  | none => readField? tags m (.ptr gz 0) "gz_state" "msg" = some .null
  | some mb => ∃ mlen, HeapRwBlock m mb (mlen + 1) 1 ∧ m.strlenAt mb 0 = some mlen ∧
      readField? tags m (.ptr gz 0) "gz_state" "msg" = some (.ptr mb 0)

theorem gzr_tight_bound {tP : Bool} {x : Int} {r : Nat} (h : x + (r : Int) ≤ 2 ^ 63 - 1) :
    if tP then x + (r : Int) ≤ 2 ^ 63 - 1 else x + (r : Int) ≤ 2 ^ 63 := by
  cases tP
  · show x + (r : Int) ≤ 2 ^ 63; omega
  · exact h

theorem gzr_inv_after_copy {tP : Bool} {tags : TypeEnv} {gEnv : Env} {m mF : Mem} {gw : GzWitness}
    {nm : Option BlockId} {ob : BlockId} {sz r : Nat}
    (h : GzStateInvBase false true true tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hout : gw.out? = some ob)
    (hnd2 : ({ gw with msg? := nm } : GzWitness).ownedList.Nodup)
    (hkeep : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → b ≠ ob → (∀ mb, gw.msg? = some mb → b ≠ mb) →
      mF.blocks b = m.blocks b)
    (hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hobm : ∀ blk, m.blocks ob = some blk → ∃ blk', mF.blocks ob = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ j < r, ∃ u : UInt8, blk'.bytes j = .byte u)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → mF.blocks b = m.blocks b)
    (hGS : ∀ fld, fld ≠ "x" → fld ≠ "how" → fld ≠ "err" → fld ≠ "msg" → fld ≠ "strm" →
      readField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? tags m (.ptr gw.gzBid 0) "gz_state" fld)
    (hposF : readField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "pos" = readField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos")
    (hnext : readField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hhave : readNatField? tags mF (.ptr gw.gzBid 0) "gzFile_s" "have" = some r)
    (hb8 : ∀ x, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → 0 ≤ x + (r : Int))
    (hZS : ∀ fld, fld ≠ "avail_in" →
      readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" fld = readField? tags m (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hHA : (readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∧
        readField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
          readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in") ∨
      (readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" "how" = some 1 ∧
        readNatField? tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0))
    (hmsgC : GzrMsgOk tags mF gw.gzBid nm)
    (herr : ∃ e, readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" "err" = some e ∧ ((nm.isSome = true → e ≠ -4) ∧ -5 ≤ e ∧ e ≤ 0))
    (hr : r ≤ sz)
    (hbound : ∀ x, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r : Int) ≤ 2 ^ 63 - 1) :
    GzStateInvBase tP true true tags gEnv mF { gw with msg? := nm } := by
  have hnd0 := h.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := h.2.1
  obtain ⟨g4, hg4, hm4⟩ := hgzm gzb hgzb
  have hpa_ne : gw.pathBid ≠ gw.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd0; rw [he] at hnd0
    exact (List.nodup_cons.mp hnd0).1 (by simp)
  have hpa_ob : gw.pathBid ≠ ob := gzr_ne_out_pre hnd0 hout (by simp)
  have hpa_m : ∀ mb, gw.msg? = some mb → gw.pathBid ≠ mb := fun mb hm => gzr_path_ne_msg hnd0 hm
  rcases h with ⟨_, _, ⟨plen, hpb, hps, hpf⟩, _, hrest⟩
  have hpa := hkeep gw.pathBid (by simp [GzWitness.ownedList]) hpa_ne hpa_ob hpa_m
  have hRI : ∀ {fld z}, (fld ≠ "x" ∧ fld ≠ "how" ∧ fld ≠ "err" ∧ fld ≠ "msg" ∧ fld ≠ "strm") →
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readIntField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2) h
  have hRN : ∀ {fld z}, (fld ≠ "x" ∧ fld ≠ "how" ∧ fld ≠ "err" ∧ fld ≠ "msg" ∧ fld ≠ "strm") →
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? tags mF (.ptr gw.gzBid 0) "gz_state" fld = some z :=
    fun hf h => readNatField?_of_field_eq (hGS _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2) h
  refine ⟨hnd2, ⟨g4, hg4, hm4.2.2.2.1.trans hgzk, hm4.2.2.1.trans hgzp, hm4.1.symm ▸ hgzs, hm4.2.1.symm ▸ hgza⟩,
    ⟨plen, hpb.congr_blocks hpa, strlenAt_congr_block hpa hps,
      by rw [hGS "path" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpf⟩, ?_, ?_⟩
  · cases nm <;> exact hmsgC
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  obtain ⟨e', he', he4⟩ := herr
  obtain ⟨junk, _, start, eof, j1, j2, j3, j4, js, jj, jh0, jh1, jhow, jeof⟩ := hmr rfl
  obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout', hst0, hib, hik, hip, hisz, hial, hinf,
    hob, hok, hop, hosz, hoal, houf, hisi, hacc, hhead, ⟨smsg, hsm, hsmc⟩, ⟨nextIn, availIn, hni, hai, hnic⟩, hcx⟩ :=
    hread ⟨hpos, rfl⟩
  rw [hout] at hout'; cases hout'
  have hinS : inBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hin]
  have hin_ne := gw_owned_other_ne hnd0 hinS
  have hin_ob : inBid ≠ ob := gzr_ne_out_pre hnd0 hout (by simp [hin])
  have hin_m : ∀ mb, gw.msg? = some mb → inBid ≠ mb := fun mb hm => gzr_ne_msg_tail hnd0 hm hinS
  have hik4 := hkeep inBid hin_ne.1 hin_ne.2.1 hin_ob hin_m
  obtain ⟨outBlk', hob', hom, hoby⟩ := hobm outBlk hob
  have hstk : ∀ b, b ∈ iw0.ownedList → mF.blocks b = m.blocks b := fun b hb => by
    have hbS : b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by
      simp only [List.mem_append, hst0, GzWitness.streamOwnedList]; exact Or.inr hb
    have hS2 : b ∈ GzWitness.streamOwnedList gw.stream? := by rw [hst0]; exact hb
    have hb' := gw_owned_other_ne hnd0 hbS
    exact hkeep b hb'.1 hb'.2.1 (gzr_ne_out_stream hnd0 hout hS2) (fun mb hm => gzr_ne_msg_tail hnd0 hm hbS)
  refine ⟨7247, fd, sz, want, direct, again, past, level, strategy, skip, e', r, xPos,
    hRI (by decide) hmodeF, hRI (by decide) f2, hRN (by decide) hszF, hRN (by decide) f4, hRI (by decide) f5,
    hRI (by decide) f6, hRI (by decide) f7, hRI (by decide) f8, hRI (by decide) f9, hRI (by decide) f10, he', hhave,
    readIntField?_of_field_eq hposF f13,
    b1, he4, b3, b4, b5, b6, b7, hb8 _ f13, gzr_tight_bound (hbound _ f13), b10, fun _ => ?_,
    fun hw => absurd hw (by decide), fun h0 => absurd h0 (by omega), fun _ => ?_, fun hw => absurd hw.2 (by decide)⟩
  rotate_left
  refine ⟨hdr, inBid, ob, iw0, inBlk, outBlk', hin, hout, hst0, hik4.trans hib, hik, hip, hisz, hial,
    by rw [hGS "in" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hinf,
    hob', hom.2.2.2.1.trans hok, hom.2.2.1.trans hop, hom.1.symm ▸ hosz, hom.2.1.symm ▸ hoal,
    by rw [hGS "out" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact houf,
    InflateStateInv.congr_blocks rfl hstk ⟨hZS "state" (by decide), hZS "zalloc" (by decide), hZS "zfree" (by decide),
      hZS "opaque" (by decide)⟩ (fun b blk hb hk hp => hroG b blk hb hk hp) hisi, ?_,
    (readField?_congr_block tags (hstk iw0.stBid (by simp [InflateWitness.ownedList]))).trans hhead,
    ⟨smsg, (hZS "msg" (by decide)).trans hsm, hsmc.imp id (fun ⟨mb, mblk, e, hb, hk, hp, mlen, hs⟩ =>
      have hm := hroG mb mblk hb hk hp; ⟨mb, mblk, e, hm.trans hb, hk, hp, mlen, strlenAt_congr_block hm hs⟩)⟩,
    ?_,
    fun _ => ⟨by omega, Or.inr ⟨0, by rw [hnext]; rfl, by omega, fun j hj => by rw [Nat.zero_add]; exact hoby j hj⟩⟩⟩
  · obtain ⟨⟨t1, e1⟩, ⟨t2, e2⟩, ⟨t3, e3⟩, ⟨t4, e4⟩⟩ := hacc
    exact ⟨⟨t1, readNatField?_of_field_eq (hZS _ (by decide)) e1⟩, ⟨t2, readNatField?_of_field_eq (hZS _ (by decide)) e2⟩,
      ⟨t3, readNatField?_of_field_eq (hZS _ (by decide)) e3⟩, ⟨t4, readIntField?_of_field_eq (hZS _ (by decide)) e4⟩⟩
  · rcases hHA with ⟨hhow, hAI⟩ | ⟨hhow, hAI⟩
    · exact ⟨nextIn, availIn, (hZS "next_in" (by decide)).trans hni, readNatField?_of_field_eq hAI hai, hnic⟩
    · refine ⟨nextIn, 0, (hZS "next_in" (by decide)).trans hni, hAI, Or.inl ⟨rfl, ?_⟩⟩
      rcases hnic with ⟨_, hn⟩ | ⟨o, ho, hoa, _⟩
      · exact hn
      · exact Or.inr ⟨o, by omega, ho⟩
  · rcases hHA with ⟨hhow, hAI⟩ | ⟨hhow, hAI⟩
    · exact ⟨junk, 0, start, eof, hRI (by decide) j1, hhow, hRI (by decide) j3, hRI (by decide) j4, js, jj,
        fun _ => rfl, fun _ => Or.inl rfl, fun h1 => absurd h1 (by decide),
        fun he => (jeof he).imp id (readNatField?_of_field_eq hAI)⟩
    · exact ⟨junk, 1, start, eof, hRI (by decide) j1, hhow, hRI (by decide) j3, hRI (by decide) j4, js, jj,
        fun h0 => absurd h0 (by omega), fun _ => Or.inr (Or.inl rfl), fun _ => hAI, fun _ => Or.inr hAI⟩

end Zlib.Proof.Gzread
