import Zlib.Proof.Deflate.Main.Lift

/-!
# `deflate()` — `DeflatePre` across a change confined to the library-owned blocks
(`Zlib.Proof.DeflateMainPreCongr`)

Used to re-enter the (frozen-pre) `ERR_RETURN` post lemma at the post-`last_flush` memory.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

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
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex")
    (hsl' : DeflateRestSlack prog.tags m' dw) :
    DeflatePre prog gEnv m0 os0 m' os [.ptr sb soff, .int .i32 flush] := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 e2
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, hti, hto, hdt, hown, hgz,
    hphase, hsbo, hfr, hm0, herr, hni, hai, hno, hao, hrd, hwr, hdis⟩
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
    ?_, ?_, ?_, hown, hgz'.trans hgz, ?_, hsbo, hfr, hm0, herr, (hSF _).trans hni, (hSN _).trans hai,
    (hSF _).trans hno, (hSN _).trans hao, ?_, ?_, hdis.1, hsl'⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb, rest⟩; injection hp with e1 e2; subst e1 e2
    exact ⟨_, _, blk, rfl, hsbB.trans hb, rest⟩
  · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hSN _).trans ht⟩
  · obtain ⟨t, ht⟩ := hdt; exact ⟨t, (hSI _).trans ht⟩
  · rcases hphase with ⟨status, hs, hsphase⟩ | ⟨hhr, hhd⟩
    · exact Or.inl ⟨status, hst'.trans hs, hsphase⟩
    · apply Or.inr
      constructor
      · rcases hhr with h0 | ⟨⟨hb, ho, blk, rfl, hbk, rest⟩, hdH, ⟨v1, r1⟩, ⟨v2, r2⟩, ⟨v3, r3⟩, ⟨v4, r4⟩,
          ⟨ep, elen, re, rel, hep⟩, ⟨np, rn, hon, hdn⟩, ⟨cp, rc, hoc, hdc⟩⟩
        · exact Or.inl h0
        have hB := hHB hb ho rfl hdH
        have rF : ∀ fld, readField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hB
        have rN : ∀ fld, readNatField? prog.tags m' (.ptr hb ho) "gz_header_s" fld =
            readNatField? prog.tags m (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hB
        refine Or.inr ⟨⟨hb, ho, blk, rfl, hB.trans hbk, rest⟩, hdH, ⟨v1, (rF _).trans r1⟩, ⟨v2, (rF _).trans r2⟩,
          ⟨v3, (rF _).trans r3⟩, ⟨v4, (rF _).trans r4⟩, ⟨ep, elen, (rF _).trans re, fun hne => (rN _).trans (rel hne), ?_⟩,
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
        · obtain ⟨k1, k2, k3, k4, k5⟩ := hst status gzidx (hst'.symm.trans hs) (hgi'.symm.trans hg)
          refine ⟨fun h69 el hel => k1 h69 el ((rN _).symm.trans hel), fun h73 np' nb noff nlen hnp hpe hl => ?_,
            fun h91 cp' cb coff clen hcp hpe hl => ?_, fun h69 he => k4 h69 ((rF _).symm.trans he),
            fun h73 he => k5 h73 ((rF _).symm.trans he)⟩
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

/-- The at-rest slack carried by `DeflatePre`. -/
theorem dm_pre_slack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) : DeflateRestSlack prog.tags m dw := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, hti, hto, hdt, hown, hgz,
    hphase, hsbo, hfr, hm0, hne, hni, hai, hno, hao, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinv0 hinv; subst e
  exact hpb.2

/-- The slack survives a change of state fields outside `restSlackFields`. -/
theorem dm_slack_of_ne {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} (fx : String)
    (hT : ∀ fld, fld ≠ fx → readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hfx : fx ∉ restSlackFields) (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m' dw :=
  DeflateRestSlack.of_fields (fun fld hf => hT fld (fun e => hfx (e ▸ hf))) h

/-- The rest predicate at the invariant's reads. -/
theorem dm_slack_full {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hsl : DeflateRestSlack tags m dw) :
    ∃ (sn se ss pl ml : Nat) (bs lv bv ma st lf : Int),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      (sn ≠ 0 → bs < (ss : Int)) ∧ (st < 113 → sn = 0) ∧ (-2 ≤ lf ∧ lf ≤ 5) ∧ bv < 8 ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
      (lv = 0 → sn = 0) ∧ readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧
      se = se ∧ ma = ma ∧ pl = pl ∧ ml = ml := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨st0, rst, _⟩, _, _, ⟨_, _, lf0, lv0, _, _, _, _, rlf, rlv, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨bs0, ml0, _, ma0, ss0, _, _, pl0, _, _, _, _, _, _, _, _, rbs, rml, _, rma, rss, _, _, rpl, _⟩⟩,
    ⟨_, _, _, _, sn0, se0, _, _, _, _, bv0, _, _, _, _, _, _, _, _, rsn, rse, _, _, _, _, rbv, _⟩, _⟩ := hinv.1
  obtain ⟨_, _, i3, i4, i5, _, i7, _, _, i10⟩ :=
    hsl sn0 se0 ss0 bs0 lv0 bv0 ma0 pl0 ml0 st0 lf0 rsn rse rss rbs rlv rbv rma rpl rml rst rlf
  exact ⟨sn0, se0, ss0, pl0, ml0, bs0, lv0, bv0, ma0, st0, lf0, rsn, rss, rbs, rst, rlf, i5, i7, i10.1, i4, rbv, i3,
    rlv, rfl, rfl, rfl, rfl⟩

/-- I12 of the rest predicate at the invariant's reads: `FINISH_STATE` has no lookahead. -/
theorem dm_slack_look {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hsl : DeflateRestSlack tags m dw)
    (h6 : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666) :
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨st0, rst, _⟩, _, _, ⟨_, _, lf0, lv0, _, _, _, _, rlf, rlv, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨bs0, ml0, _, ma0, ss0, _, _, pl0, _, _, _, _, _, _, _, _, rbs, rml, _, rma, rss, _, _, rpl, _⟩⟩,
    ⟨_, _, _, _, sn0, se0, _, _, _, _, bv0, _, _, _, _, _, _, _, _, rsn, rse, _, _, _, _, rbv, _⟩, _⟩ := hinv.1
  have e : st0 = 666 := by rw [rst] at h6; exact Option.some.inj h6
  subst e
  exact (hsl sn0 se0 ss0 bs0 lv0 bv0 ma0 pl0 ml0 666 lf0 rsn rse rss rbs rlv rbv rma rpl rml rst rlf).2.2.2.2.2.2.2.2.2.2.2 rfl

/-- The `DMExtra.st` clause from the rest predicate (I1–I4, I2 via `DeflateRestSlack.i2_le`). -/
theorem dm_slack_st6 {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hsl : DeflateRestSlack tags m dw) :
    ∀ (sn se ss : Nat) (bs lvl bv : Int),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      sn + 3 ≤ se ∧ (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 2 ^ 30 + 1 ∧ (lvl = 0 → sn = 0) ∧ bv < 8 := by
  intro sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
  obtain ⟨_, _, _, _, _, _, _, _, ⟨st0, rst, _⟩, _, _, ⟨_, _, lf0, _, _, _, _, _, rlf, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, ml0, _, ma0, _, _, _, pl0, _, _, _, _, _, _, _, _, _, rml, _, rma, _, _, _, rpl, _, _, _, _, _, _, _,
        _, _, _, _, _, _, hma, _⟩⟩, _⟩ := hinv.1
  obtain ⟨i1, i2, i3, i4, _⟩ := hsl sn se ss bs lvl bv ma0 pl0 ml0 st0 lf0 r1 r2 r3 r4 r5 r6 rma rpl rml rst rlf
  have := DeflateRestSlack.i2_le hma i2
  exact ⟨i1, by omega, i3, i4⟩

/-- The slack across a `last_flush` write (I10 for the new value). -/
theorem dm_slack_lf {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw)
    (hT : ∀ fld, fld ≠ "last_flush" → readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hnew : ∀ v, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" = some v → -2 ≤ v ∧ v ≤ 5)
    (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m' dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have tN : ∀ fld, fld ≠ "last_flush" → readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hT fld hf]
  have tI : ∀ fld, fld ≠ "last_flush" → readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hT fld hf]
  obtain ⟨_, _, lf0, _, _, _, _, _, r3, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
  rw [tN _ (by decide)] at h1 h2 h3 h8 h9
  rw [tI _ (by decide)] at h4 h5 h6 h7 h10
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := h a b c d e f g k l n lf0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r3
  exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, hnew o h11, i10.2.1,
    fun h66 => (tN "lookahead" (by decide)).trans (i10.2.2 h66)⟩

/-- The slack across a `status` write (I7: a new status below `BUSY_STATE` is the old one). -/
theorem dm_slack_st {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness}
    (hT : ∀ fld, fld ∈ restSlackFields → fld ≠ "status" → readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hnew : ∀ v, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some v → v < 113 →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some v)
    (hold : ∃ v, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some v)
    (h11 : ∀ v, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some v → (v = 42 ∨ v = 666) →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some v ∨
      ∀ ma bs ss sn, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
        readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
        readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
        readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
        ma = 0 ∧ bs = (ss : Int) ∧ sn = 0)
    (h12 : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∨
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666)
    (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m' dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11'
  have h1' := h1; have h3' := h3; have h4' := h4; have h7' := h7
  have tN : ∀ fld, fld ∈ restSlackFields → fld ≠ "status" →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld h0 hf => by
    unfold readNatField?; rw [hT fld h0 hf]
  have tI : ∀ fld, fld ∈ restSlackFields → fld ≠ "status" →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld h0 hf => by
    unfold readIntField?; rw [hT fld h0 hf]
  obtain ⟨st0, r0⟩ := hold
  rw [tN _ (by simp [restSlackFields]) (by decide)] at h1 h2 h3 h8 h9
  rw [tI _ (by simp [restSlackFields]) (by decide)] at h4 h5 h6 h7 h11'
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := h a b c d e f g k l st0 o h1 h2 h3 h4 h5 h6 h7 h8 h9 r0 h11'
  refine ⟨i1, i2, i3, i4, i5, i6, fun hn => ?_, i8, i9, i10.1, fun hn => ?_, fun hn => ?_⟩
  · have e := Option.some.inj ((hnew n h10 hn).symm.trans r0)
    subst e; exact i7 hn
  · rcases h11 n h10 hn with e | hh
    · have e' := Option.some.inj (e.symm.trans r0); subst e'; exact i10.2.1 hn
    · exact hh g d c a h7' h4' h3' h1'
  · subst hn
    rcases h12 h10 with hl | e
    · exact hl
    · have e' := Option.some.inj (e.symm.trans r0); subst e'
      exact (tN "lookahead" (by simp [restSlackFields]) (by decide)).trans (i10.2.2 rfl)

theorem dm_lf_new {tags : TypeEnv} {m : Mem} {p : Val} {flush : BitVec IntKind.i32.bits}
    (hrd : readField? tags m p "internal_state" "last_flush" = some (.int .i32 flush))
    (f0 : 0 ≤ flush.toInt) (f5 : flush.toInt ≤ 5) :
    ∀ v, readIntField? tags m p "internal_state" "last_flush" = some v → -2 ≤ v ∧ v ≤ 5 := by
  intro v hv; unfold readIntField? at hv; rw [hrd] at hv; simp at hv; omega

theorem dm_lf_new1 {tags : TypeEnv} {m : Mem} {p : Val}
    (hrd : readField? tags m p "internal_state" "last_flush" = some (.int .i32 (-1))) :
    ∀ v, readIntField? tags m p "internal_state" "last_flush" = some v → -2 ≤ v ∧ v ≤ 5 := by
  intro v hv; unfold readIntField? at hv; rw [hrd] at hv; simp at hv; subst hv; decide

theorem dm_int_le_nat {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {z : Int} {n : Nat}
    (hz : readIntField? tags m p st fld = some z) (hn : readNatField? tags m p st fld = some n) : z ≤ n := by
  unfold readIntField? at hz; unfold readNatField? at hn
  cases hr : readField? tags m p st fld with
  | none => simp [hr] at hz
  | some v =>
    rw [hr] at hz hn
    match v, hz, hn with
    | .int k bv, hz, hn =>
      simp only [bind, Option.bind] at hz hn
      injection hz with hz; subst hz
      cases hs : k.signed
      · simp only [hs, Bool.not_false, ↓reduceIte] at hn
        injection hn with hn; subst hn
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
        split at hn
        · injection hn with hn; subst hn; omega
        · cases hn
    | .undef, hz, _ => simp [bind, Option.bind] at hz
    | .void, hz, _ => simp [bind, Option.bind] at hz
    | .ptr _ _, hz, _ => simp [bind, Option.bind] at hz
    | .null, hz, _ => simp [bind, Option.bind] at hz
    | .fnPtr _, hz, _ => simp [bind, Option.bind] at hz
    | .vaList _, hz, _ => simp [bind, Option.bind] at hz

/-- The slack across `flush_pending` (which keeps all slack fields except `bi_valid`, and keeps
`bi_valid < 8`). -/
theorem dm_slack_ffp {tags : TypeEnv} {m3 m4 : Mem} {dw : DeflateWitness} {b : Nat}
    (hsl : DeflateRestSlack tags m3 dw)
    (hT : ∀ fld, fld ∈ restSlackFields → fld ≠ "bi_valid" →
      readField? tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m3 (.ptr dw.stBid 0) "internal_state" fld)
    (hbv3 : ∃ z3, readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some z3)
    (hb4 : readNatField? tags m4 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b) (hb : b < 8) :
    DeflateRestSlack tags m4 dw := by
  intro sn se ss bs lv z ma pl ml st lf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have tN : ∀ fld, fld ∈ restSlackFields → fld ≠ "bi_valid" →
      readNatField? tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readNatField?; rw [hT fld h1 h2]
  have tI : ∀ fld, fld ∈ restSlackFields → fld ≠ "bi_valid" →
      readIntField? tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readIntField?; rw [hT fld h1 h2]
  obtain ⟨z3, hz3⟩ := hbv3
  have := hsl sn se ss bs lv z3 ma pl ml st lf ((tN _ (by simp [restSlackFields]) (by decide)).symm.trans h1)
    ((tN _ (by simp [restSlackFields]) (by decide)).symm.trans h2)
    ((tN _ (by simp [restSlackFields]) (by decide)).symm.trans h3)
    ((tI _ (by simp [restSlackFields]) (by decide)).symm.trans h4)
    ((tI _ (by simp [restSlackFields]) (by decide)).symm.trans h5) hz3
    ((tI _ (by simp [restSlackFields]) (by decide)).symm.trans h7)
    ((tN _ (by simp [restSlackFields]) (by decide)).symm.trans h8)
    ((tN _ (by simp [restSlackFields]) (by decide)).symm.trans h9)
    ((tI _ (by simp [restSlackFields]) (by decide)).symm.trans h10)
    ((tI _ (by simp [restSlackFields]) (by decide)).symm.trans h11)
  have hzle := dm_int_le_nat h6 hb4
  obtain ⟨i1, i2, i3, _, i5, i6, i7, i8, i9, i10⟩ := this
  exact ⟨i1, i2, i3, by omega, i5, i6, i7, i8, i9, i10.1, i10.2.1,
    fun h66 => (tN "lookahead" (by simp [restSlackFields]) (by decide)).trans (i10.2.2 h66)⟩

end Zlib.Proof
