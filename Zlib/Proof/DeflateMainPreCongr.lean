import Zlib.Proof.DeflateMainLift

/-!
# `deflate()` — `DeflatePre` across a change confined to the library-owned blocks
(`Zlib.Proof.DeflateMainPreCongr`)

Used to re-enter the (frozen-pre) `ERR_RETURN` post lemma at the post-`last_flush` memory.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_pre_congr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw)
    (hob : ∀ x, x ∉ dw.ownedList → m'.blocks x = m.blocks x)
    (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os)
    (hgz' : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hst' : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status")
    (hgi' : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex") :
    DeflatePre prog gEnv m0 os0 m' os [.ptr sb soff, .int .i32 flush] := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 e2
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, hti, hto, hdt, hown, hgz,
    hhr, hhd, hsbo, hfr, hm0, herr, hni, hai, hno, hao, hrd, hwr, hdis⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e3; subst e1 e3
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hsbB : m'.blocks sb = m.blocks sb := hob sb hsbo
  have hO : ∀ p, DisjointFrom p owned → ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b :=
    fun p hd b hp => hob b (fun hm => hd b hp (hown b hm))
  have hO2 : ∀ p, DisjointFrom p (fun b => b ∈ dw0.ownedList ∨ b = sb) → ∀ b, PtrBlock p = some b →
      m'.blocks b = m.blocks b := fun p hd b hp => hob b (fun hm => hd b hp (Or.inl hm))
  have hcs : ∀ p, DisjointFrom p owned → OptCString m p → OptCString m' p := by
    intro p hd hc
    rcases hc with h0 | ⟨b, o, len, rfl, hs⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, o, len, rfl, by unfold Mem.strlenAt at hs ⊢; rw [hO _ hd b rfl]; exact hs⟩
  have hSF : ∀ fld, readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbB
  have hSN : ∀ fld, readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsbB
  have hSI : ∀ fld, readIntField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsbB
  -- header block facts
  have hHB : ∀ hb ho, hd = .ptr hb ho → DisjointFrom hd owned → m'.blocks hb = m.blocks hb :=
    fun hb ho e hdj => hO _ hdj hb (by rw [e]; rfl)
  refine ⟨hlib', .ptr sb soff, flush, rfl, Or.inr ⟨sb, soff, dw0, nI, nO, aI, aO, owned, hd, rfl, ?_, hinv',
    ?_, ?_, ?_, hown, hgz'.trans hgz, ?_, ?_, hsbo, hfr, hm0, herr, (hSF _).trans hni, (hSN _).trans hai,
    (hSF _).trans hno, (hSN _).trans hao, ?_, ?_, hdis⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb, rest⟩; injection hp with e1 e2; subst e1 e2
    exact ⟨_, _, blk, rfl, hsbB.trans hb, rest⟩
  · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hdt; exact ⟨t, (hSI _).trans ht⟩
  · rcases hhr with h0 | ⟨⟨hb, ho, blk, rfl, hbk, rest⟩, hdH, ⟨v1, r1⟩, ⟨v2, r2⟩, ⟨v3, r3⟩, ⟨v4, r4⟩,
      ⟨ep, elen, re, rel, hep⟩, ⟨np, rn, hon, hdn⟩, ⟨cp, rc, hoc, hdc⟩⟩
    · exact Or.inl h0
    have hB := hHB hb ho rfl hdH
    have rF : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
        readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hB
    have rN : ∀ fld, readNatField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
        readNatField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hB
    refine Or.inr ⟨⟨hb, ho, blk, rfl, hB.trans hbk, rest⟩, hdH, ⟨v1, (rF _).trans r1⟩, ⟨v2, (rF _).trans r2⟩,
      ⟨v3, (rF _).trans r3⟩, ⟨v4, (rF _).trans r4⟩, ⟨ep, elen, (rF _).trans re, (rN _).trans rel, ?_⟩,
      ⟨np, (rF _).trans rn, hcs np hdn hon, hdn⟩, ⟨cp, (rF _).trans rc, hcs cp hdc hoc, hdc⟩⟩
    rcases hep with h0 | ⟨⟨b, o, blk', hp, hbk', rest'⟩, hdE⟩
    · exact Or.inl h0
    · subst hp; exact Or.inr ⟨⟨b, o, blk', rfl, (hO _ hdE b rfl).trans hbk', rest'⟩, hdE⟩
  · rcases hhd with h0 | ⟨⟨hpd, he, hn, hc⟩, hdo, hst⟩
    · exact Or.inl h0
    -- `hd` is non-null here; recover its block facts from `DeflateHeaderReady`
    rcases hhr with h0 | ⟨⟨hb, ho, blk, rfl, hbk, rest⟩, hdH, _, _, _, _, ⟨ep, elen, re, rel, hep⟩,
      ⟨np, rn, hon, hdn⟩, ⟨cp, rc, hoc, hdc⟩⟩
    · exact Or.inl h0
    have hB := hHB hb ho rfl hdH
    have rF : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
        readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hB
    have rN : ∀ fld, readNatField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
        readNatField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hB
    refine Or.inr ⟨⟨hpd, fun e h => he e ((rF _).symm.trans h), fun e h => hn e ((rF _).symm.trans h),
      fun e h => hc e ((rF _).symm.trans h)⟩, ?_, fun status gzidx hs hg => ?_⟩
    · rcases hdo with h0 | ⟨hpd', he', hn', hc'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hpd', fun e h => he' e ((rF _).symm.trans h), fun e h => hn' e ((rF _).symm.trans h),
          fun e h => hc' e ((rF _).symm.trans h)⟩
    · obtain ⟨k1, k2, k3⟩ := hst status gzidx (hst'.symm.trans hs) (hgi'.symm.trans hg)
      refine ⟨fun h69 el hel => k1 h69 el ((rN _).symm.trans hel), fun h73 np' nb noff nlen hnp hpe hl => ?_,
        fun h91 cp' cb coff clen hcp hpe hl => ?_⟩
      · have e : np' = np := by rw [(rF _).symm.trans hnp] at rn; exact Option.some.inj rn
        subst e; subst hpe
        exact k2 h73 _ nb noff nlen ((rF _).symm.trans hnp) rfl (by
          unfold Mem.strlenAt at hl ⊢; rw [← hO _ hdn nb rfl]; exact hl)
      · have e : cp' = cp := by rw [(rF _).symm.trans hcp] at rc; exact Option.some.inj rc
        subst e; subst hpe
        exact k3 h91 _ cb coff clen ((rF _).symm.trans hcp) rfl (by
          unfold Mem.strlenAt at hl ⊢; rw [← hO _ hdc cb rfl]; exact hl)
  · rcases hrd with h0 | ⟨⟨b, o, blk, hp, hb, rest⟩, hdj⟩
    · exact Or.inl h0
    · subst hp; exact Or.inr ⟨⟨b, o, blk, rfl, (hO2 _ hdj b rfl).trans hb, rest⟩, hdj⟩
  · rcases hwr with h0 | ⟨⟨b, o, blk, hp, hb, rest⟩, hdj⟩
    · exact Or.inl h0
    · subst hp; exact Or.inr ⟨⟨b, o, blk, rfl, (hO2 _ hdj b rfl).trans hb, rest⟩, hdj⟩

end Zlib.Proof
