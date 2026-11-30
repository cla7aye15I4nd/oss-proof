import Zlib.Proof.Deflate.Stored.EmitC

/-!
# `deflate_stored` final block: `DsTailEmitEndOk` (`Zlib.Proof.DeflateStoredEmitD`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_emit_len (bv pbs wsz ai lft hvN mbkN lenN : Nat) (f : Int)
    (hbv : bv < 8) (hw0 : 0 < wsz) (hpbs : 8 ≤ pbs)
    (hhv : hvN = min (pbs - (bv + 42) / 8) 65535) (hmbk : mbkN = min hvN wsz) (hlen : lenN = min lft hvN)
    (hcond : mbkN ≤ lft ∨ ((((lft ≠ 0 ∨ f = 4) ∧ f ≠ 0) ∧ ai = 0) ∧ lft ≤ hvN))
    (hnl : ¬ ((f = 4 ∧ ai = 0) ∧ lenN = lft)) : 1 ≤ lenN := by
  have hH : (bv + 42) / 8 ≤ 6 := by omega
  rcases hcond with h | ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
  · omega
  · rcases h1 with h1 | h1
    · omega
    · rcases Nat.eq_zero_or_pos lft with h0 | h0
      · exact absurd ⟨⟨h1, h3⟩, by omega⟩ hnl
      · omega

theorem ds_tuple1_emit {tags : TypeEnv} {m mX : Mem} {dw : DeflateWitness} {f : Int} {a ss lenN : Nat} {bs : Int}
    (hN : ∀ fld, fld ∈ (["lookahead", "match_available"] : List String) →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hI : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level")
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hssX : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hbs : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (hbsX : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "block_start" = some (bs + lenN))
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (h0 : 0 ≤ bs) (hle : bs + lenN ≤ ss) :
    (deflateEmitTuple tags mX dw a f).1 + lenN = (deflateEmitTuple tags m dw a f).1 := by
  simp only [deflateEmitTuple]
  rw [hN "lookahead" (by simp), hN "match_available" (by simp), hI, hss, hssX, hbs, hbsX, hlvl]
  have h1 : (0 : Int) ≤ bs + lenN := by omega
  simp only [Option.getD_some, beq_self_eq_true, Bool.true_and, h0, h1, decide_true, ↓reduceIte]
  omega

theorem ds_ao_zero (aO bv len pd : Nat) (hA : aO ≤ (bv + 42) / 8 + len) (hpd : pd = 0 + (bv + 10) / 8 + 4 + len) :
    aO - min pd aO = 0 := by omega

theorem ds_le3 (a b c len : Nat) (h1 : a + len = b) (h2 : b ≤ c) (h3 : c ≤ a) : a = c := by omega

theorem ds_lt3 (a b c len : Nat) (h1 : a + len = b) (h2 : b ≤ c) (h3 : 1 ≤ len) : a < c := by omega

theorem dsTailEmitEndOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DsTailEmitEndOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used n hr0 hs0 hent hg3
  obtain ⟨r, stk, m3, os⟩ := s
  obtain ⟨s2, hg2, hreg3, hstk3, sbF, soffF, hstrmF, _, hpostF⟩ := hg3
  obtain ⟨r2, stk2, m4, os2⟩ := s2
  simp only at hreg3 hstk3 hstrmF hpostF
  obtain ⟨s1, hg1, hreg, hstk, hos, bs, lenv, hlen1, hbs1, hmut, hbs4, hrf4⟩ := hg2
  obtain ⟨sh, hg, hreg1, hstk1, winBid, o, lenv', lastv, hlen, hlastR, hpost⟩ := hg1
  obtain ⟨r0, lenv'', lft, hv, lastv', ai, hF, hC13, hstk0, hlenR, hregs0, hL, hH, ⟨sbA, soffA, hstrmA, haiA⟩, elen,
    elast⟩ := hg
  obtain ⟨⟨⟨_, hosB, hsr0, _, hfd0, hbd0, _, hT, hpendB, hsym, _, _, hbvB, _, hfs0, hnm0, hoth, ⟨bsB, hbsB, hbsB0⟩, htup,
    hbrk⟩, hlast0, hregsD, hfill⟩, hv', mbk, lft', hH', hM', hL', bvN, pbs, wsz, ss, bs', rbvN, rpbs, rwz, rss, rbs,
    ehv, embk, elft⟩ := hF
  simp only at hreg hstk hos hmut hbs4 hrf4 hsr0 hT hsym hoth hbsB hregsD hL' rss rbs hosB hfd0 hbd0 hpendB hbvB
  simp only at hfs0 hnm0 htup hbrk hlast0 hfill hH' hM' rbvN rpbs rwz
  have e2 := ds_reg_u32_uniq hL' hL
  subst lft'
  have e2' := ds_reg_u32_uniq hH' hH
  subst hv'
  obtain ⟨vl, hvl⟩ := hregsD "len" (by simp)
  have hl2 : sh.regs.lookup "len" = some (.int .u32 lenv'', .int .u32) := by
    rw [hregs0, RegEnv.lookup_set_ne _ _ _ (by decide)]; exact RegEnv.lookup_set_eq _ hvl
  have e5 : lenv' = lenv'' := ds_reg_u32_uniq hlen hl2
  have e6 : lenv = lenv' := ds_reg_u32_uniq (by rw [← hreg1]; exact hlen1) hlen
  subst e5 e6
  have hlt2 : sh.regs.lookup "last" = some (.int .i32 lastv', .int .i32) := by
    rw [hregs0]
    exact RegEnv.lookup_set_eq (ov := .int .i32 0) (oty := .int .i32) _
      (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast0)
  have elv : lastv = lastv' := by
    have := hlastR.symm.trans hlt2
    cases this; rfl
  subst lastv
  obtain ⟨⟨_, hos1, hlib1, sPtr, bufPtr, sl, lst, strmPtr, dw', pd, bvv, pd', hargs, hsp, hinvPre, hinv1, rpd, rbvv,
    rpd', hpd', rbv0, _, hflds, hfr1, _, _⟩, dwT0, _, hleT⟩ := hpost
  have hT0 := hT
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk', hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT0
  subst hstd
  have esp : sPtr = .ptr dw.stBid 0 := ((List.cons.inj hargs).1).symm
  subst esp
  have edw : dw'.stBid = dw.stBid := by
    simp only [Val.ptr.injEq, and_true] at hsp; exact hsp.symm
  have edw' : dw' = dw := ds_dw_unique hinvPre.1 hinv.1 edw
  subst dw'
  have hstrmSh := hinv.1.2.2.2.2.2.2.2.1
  have estrm : strmPtr = .ptr sb soff := Option.some.inj (hinvPre.1.2.2.2.2.2.2.2.1.symm.trans hstrmSh)
  subst estrm
  have esA := hstrmA.symm.trans hstrmSh
  simp only [Option.some.injEq, Val.ptr.injEq] at esA
  obtain ⟨esA1, esA2⟩ := esA
  subst sbA soffA
  have eai := Option.some.inj (haiA.symm.trans rai)
  subst ai
  have e3 : bs' = bs := by
    have : readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "block_start" =
        readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "block_start" := by
      unfold readIntField?; rw [hflds "block_start" (by decide)]
    exact Option.some.inj (rbs.symm.trans (this.symm.trans hbs1))
  subst bs'
  have ebB : bsB = bs := Option.some.inj (hbsB.symm.trans rbs)
  subst bsB
  have ebv := Option.some.inj (rbvv.symm.trans rbvN)
  subst bvv
  have epd := Option.some.inj (rpd.symm.trans hpendB)
  subst epd
  -- blocks
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsbS : (sh.mem.blocks sb).isSome := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsb1 : s1.mem.blocks sb = sh.mem.blocks sb :=
    hfr1.1 sb hsbS (fun hh => hh.elim (fun e => hsb'.1 e) (fun e => hsb'.2.2.2.2 e))
  have hsb4 : m4.blocks sb = sh.mem.blocks sb := (hmut.2.1 sb hsb'.1).trans hsb1
  -- the invariant after `block_start += len` (as in `dsTailFlushPreOk_holds`)
  obtain ⟨sblk, hsblk, hsk, hspm, hssz, hsal⟩ := hinv1.1.2.1
  obtain ⟨sblk', hsblk', hmeta, _⟩ := hmut.2.2 sblk hsblk
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5968 →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags s1.mem dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty hsz
    have hto := int64_ofNat_toInt_dw (n := off) (by omega)
    exact ds_readVal_memMut hmut hsblk (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
      (Or.inl (by rw [hto, Int.toNat_natCast]; omega))
  have hss1 : readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
    unfold readNatField?; rw [hflds "strstart" (by decide)]; exact rss
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp2 : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst esp2
  have hxE := ds_extra_of_pre hpreE.1
  have hI1 : ∀ fld, fld ∈ dsTailFixed → readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?
    rw [hflds fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      hfz fld hf]
  have hlvl1 : readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    rw [hI1 "level" (by decide)]; exact hlvl
  have hlf1 : ∃ lf, readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf, hne⟩ := hxE.1
    exact ⟨lf, by rw [hI1 "last_flush" (by decide)]; exact hlf, hne⟩
  have hlenle : lenv.toNat ≤ lft.toNat := by rw [elen]; exact Nat.min_le_left _ _
  have h30 : (ss : Int) - bs ≤ 2 ^ 30 := by
    obtain ⟨_, _, ss2, _, bs2, _, _, rss2, rbs2, _, _, _, _, e6'⟩ := ds_inv_win hinv
    rw [Option.some.inj (rss.symm.trans rss2), Option.some.inj (rbs.symm.trans rbs2)]; exact e6'
  obtain ⟨A0, A1, A2⟩ := ds_fp_arith bs ss lft.toNat lenv.toNat hbsB0 elft hlenle h30
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ds_inv_setBlockStart0 hinv1 (fun _ _ => readField?_congr_block _ (hmut.2.1 sb hsb'.1))
      (hmut.2.1 _ (fun e => hnd.1.1 e.symm)) (hmut.2.1 _ (fun e => hnd.1.2.1 e.symm))
      (hmut.2.1 _ (fun e => hnd.1.2.2.1 e.symm)) (hmut.2.1 _ (fun e => hnd.1.2.2.2 e.symm))
      ⟨sblk', hsblk', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hspm, by rw [hmeta.1]; exact hssz,
        by rw [hmeta.2.1]; exact hsal⟩
      hrf4 hrv hss1 hbs4 A0 A1 A2 hlvl1 rfl hlf1
  -- `DsTailSt` across `_tr_stored_block`, `block_start += len`, `flush_pending`
  have hT1 : DsTailSt prog gEnv m0 os0 s0.mem s1.mem sh.os dw.stBid flush :=
    ds_tailSt_own hT (by rw [← hos1]; exact hlib1)
      (fun d sb2 soff2 e hinvm => by
        have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
        subst d
        have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hstrmSh)
        simp only [Val.ptr.injEq] at es
        obtain ⟨e1, e2⟩ := es
        subst sb2 soff2
        refine ⟨hinv1, ⟨_, _, by rw [hos1] at hleT; exact hleT⟩, fun b hb hs => hfr1.1 b hs (by
          rintro (e | e)
          · exact hb (by simp [e, DeflateWitness.ownedList])
          · exact hb (by simp [e, DeflateWitness.ownedList]))⟩)
      (fun fld hf => hflds fld (by
        simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hT2 : DsTailSt prog gEnv m0 os0 s0.mem m4 sh.os dw.stBid flush :=
    ds_tailSt_stwrite hT1 hmut (fun d sb2 soff2 e hinvm => by
        have ed := ds_dw_unique hinvm.1 hinv1.1 e.symm
        subst d
        have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hinv1.1.2.2.2.2.2.2.2.1)
        simp only [Val.ptr.injEq] at es
        obtain ⟨e1, e2⟩ := es
        subst sb2 soff2
        exact hinv4)
      (fun fld hf => hrf4 fld (by
        simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hstrm4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    (hrf4 "strm" (by decide)).trans ((hflds "strm" (by decide)).trans hstrmSh)
  have esF := hstrmF.symm.trans hstrm4
  simp only [Option.some.injEq, Val.ptr.injEq] at esF
  obtain ⟨eF1, eF2⟩ := esF
  subst sbF soffF
  have hos4 : os2 = sh.os := hos.trans hos1
  rw [hos4] at hpostF
  obtain ⟨hosF, hT3, hstF, hzF, hvals⟩ := ds_tailSt_flush hT2 hstrm4 hpostF
  subst hosF
  -- values at `m4`
  have hao4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some aOut := by
    rw [readNatField?_congr_block _ hsb4]; exact rao
  have hpd4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending" = some pd' := by
    unfold readNatField? at rpd' ⊢; rw [hrf4 _ (by decide)]; exact rpd'
  have hbv4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 := by
    have := readNatField?_of_readIntField?_nonneg rbv0 (Int.le_refl 0)
    unfold readNatField? at this ⊢; rw [hrf4 _ (by decide)]; exact this
  obtain ⟨hao3, hpd3, hbv3⟩ := hvals aOut pd' hao4 hpd4 hbv4
  -- the stored length
  have esl : sl = BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv) := by
    obtain ⟨_, t1⟩ := List.cons.inj hargs
    obtain ⟨_, t2⟩ := List.cons.inj t1
    obtain ⟨e, _⟩ := List.cons.inj t2
    cases e; rfl
  have hslN : sl.toNat = lenv.toNat := by
    rw [esl]
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lenv.isLt (by decide))
  rw [hslN] at hpd'
  -- invariant facts at `sh`
  have hinvC := hinv
  rcases hinvC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbI, pbsI, _, _, _, _, _, _, _, _, biValid, _, _, _, rpbsI, _, _, _, _,
    _, _, _, _, _, _, r13, _, k1, _, k3, _, _, _, k7, _⟩
  have epbs := Option.some.inj (rpbsI.symm.trans rpbs)
  have hpbs8 : 8 ≤ pbs := by rw [← epbs, k3]; omega
  have hbv8 : bvN < 8 := by
    obtain ⟨bvI, hbvI, hlt⟩ := hbvB
    have e1 := Option.some.inj (hbvI.symm.trans r13)
    subst e1
    have := Option.some.inj ((readNatField?_of_readIntField?_nonneg r13 k7).symm.trans rbvN)
    omega
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsizeI, _, _, _, rwsI, _, _, b9, _, ews, _⟩
  have ewsI := Option.some.inj (rwsI.symm.trans rwz)
  have hw0 : 0 < wsz := by rw [← ewsI, ews]; exact Nat.two_pow_pos _
  obtain ⟨_, _, _, _, _, rwz2, _, _, _, _, _, hw32, _, _⟩ := ds_inv_win hinv
  have hw32' : wsz ≤ 32768 := by have := Option.some.inj (rwz2.symm.trans rwz); omega
  -- the loop's `min_block`
  obtain ⟨_, sbE, soffE, pbsE, wszE, _, hstrmE0, rpbsE, rwzE, _, hmbE, _⟩ := hent
  have hfzN : ∀ fld, fld ∈ dsTailFixed → readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hfz fld hf]
  have q1 := Option.some.inj (rpbsE.symm.trans ((hfzN _ (by decide)).symm.trans rpbs))
  have q2 := Option.some.inj (rwzE.symm.trans ((hfzN _ (by decide)).symm.trans rwz))
  subst pbsE wszE
  -- the break reason, at `sh`
  have hmb0 : s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32) := by rw [hr0]; rfl
  obtain ⟨sbX, soffX, bvX, aInX, aOutX, ssX, bksX, g1, g2, g3, g4, g5, g6, hc⟩ := hbrk 0 mb hlast0 rfl hmb0
  have esX := Option.some.inj (g1.symm.trans hstrmSh)
  simp only [Val.ptr.injEq] at esX
  obtain ⟨esX1, esX2⟩ := esX
  subst sbX soffX
  have x1 := Option.some.inj (g2.symm.trans rbvN)
  have x2 := Option.some.inj (g3.symm.trans rai)
  have x3 := Option.some.inj (g4.symm.trans rao)
  have x4 := Option.some.inj (g5.symm.trans rss)
  have x5 := Option.some.inj (g6.symm.trans rbs)
  subst bvX aInX aOutX ssX bksX
  have hT' : (ss : Int) - bs + aIn = (lft.toNat : Int) + aIn := by rw [elft]
  rw [hT'] at hc
  -- the final-block condition and the fill facts
  have hcp := (hC13 hv mbk lft sb soff aIn hH hM' hL hstrmSh rai).mpr rfl
  have hcond : mbk.toNat ≤ lft.toNat ∨
      ((((lft.toNat ≠ 0 ∨ flush.toInt = 4) ∧ flush.toInt ≠ 0) ∧ aIn = 0) ∧ lft.toNat ≤ hv.toNat) := by
    rcases hcp with h1 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inl h1
    · refine Or.inr ⟨⟨⟨h1.imp_left (fun hne h0 => hne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))), h2⟩, h3⟩, h4⟩
  have hfill' : 0 < aIn → wsz ≤ lft.toNat := fun hp => by
    have := (hfill sb soff aIn ss bs wsz hstrmSh rai rss rbs rwz).1 hp
    omega
  obtain ⟨O1, O2⟩ := ds_emit_out bvN pbs wsz aOut aIn lft.toNat hv.toNat mbk.toNat lenv.toNat mb.toNat
    flush.toInt hbv8 hw0 hw32' hpbs8 ehv embk elen hmbE hc hcond hfill'
  have hH42 : (bvN + 10) / 8 + 4 = (bvN + 42) / 8 := by omega
  -- the emission tuple
  have hlvlSh : readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    unfold readIntField? at hlvl ⊢; rw [hfz "level" (by decide)]; exact hlvl
  have hR3 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used", "block_start"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hstF fld (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]))).trans
      ((hrf4 fld (fun e => hf (by simp [e]))).trans (hflds fld (fun hm => hf (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]))))
  have hRN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used", "block_start"] : List String) →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hR3 fld hf]
  have hRI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used", "block_start"] : List String) →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hR3 fld hf]
  have hbs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (bs + lenv.toNat) := by
    unfold readIntField? at hbs4 ⊢; rw [hstF _ (by decide)]; exact hbs4
  have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
    rw [hRN _ (by decide)]; exact rss
  have hsym3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    rw [hRN _ (by decide)]; exact hsym
  have key := ds_tuple1_emit (m := sh.mem) (mX := m3) (dw := dw) (f := flush.toInt) (a := aIn)
    (fun fld hf => hRN fld (by
      rcases (by simpa using hf : fld = "lookahead" ∨ fld = "match_available") with rfl | rfl <;> decide))
    (hRI _ (by decide)) rss hss3 rbs hbs3 hlvlSh hbsB0 A1
  have hzm3 : ∀ fld, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld :=
    fun _ h => h
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aIn := by
    unfold readNatField?; rw [hzF "avail_in" (by simp)]
    have := rai; unfold readNatField? at this; rw [readField?_congr_block _ hsb4]; exact this
  -- the invariant at `m3`
  have hT3c := hT3
  obtain ⟨_, dw3, sb3, soff3, _, _, _, _, _, _, _, _, hstd3, _, _, _, _, _, _, _, hinv3, _⟩ := hT3c
  have hdw3 : dw3 = dw := ds_dw_unique2 hinv3.1 hinv.1 hstd3.symm (fun fld hf => by
    rw [← hstd3]
    exact hR3 fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide))
  subst dw3
  -- registers
  have hRr : ∀ x, x ≠ "len" → x ≠ "last" → r.lookup x = r0.lookup x := fun x h1 h2 => by
    rw [hreg3, hreg, hreg1, hregs0, RegEnv.lookup_set_ne _ _ _ (Ne.symm h2), RegEnv.lookup_set_ne _ _ _ (Ne.symm h1)]
  have hlastr : r.lookup "last" = some (.int .i32 lastv', .int .i32) := by
    rw [hreg3, hreg, hreg1]; exact hlt2
  have hlenr : r.length = n := by rw [hreg3, hreg, hreg1, hregs0]; simp [hlenR]
  have hstkr : stk = [] := by rw [hstk3, hstk, hstk1, hstk0]
  subst hstkr
  rw [SymState.exitBlock_self_ds (SymState.mk r [] m3 sh.os) (S := 0) hlenr rfl]
  refine ⟨rfl, hosB, (hRr "s" (by decide) (by decide)).trans hsr0, (hRr _ (by decide) (by decide)).trans hfs0,
    (hRr _ (by decide) (by decide)).trans hnm0, lastv', hlastr, ?_, hT3, fun d hd => ?_, ?_⟩
  · rw [elast]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rcases hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, biV3, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, r13', _, _, _, _, _, _, _, k7', _⟩
    have := Option.some.inj ((readNatField?_of_readIntField?_nonneg r13' k7').symm.trans hbv3)
    have hx3 := ds_restX_of_tailSt hT3
    exact ds_restSlack_stBid hd (ds_restSlack_bs0 hinv3 hsym3 ⟨_, hbs3, by omega⟩ ⟨biV3, r13', by omega⟩
      (by first | exact hx3 | (rw [← hd]; exact hx3) | (rw [hd]; exact hx3) | (subst hd; exact hx3)))
  · intro d sb2 soff2 aInE2 aIn2 aOE2 aOut2 look mav hst2 hinv2 f1 f2 f3 f4 f5 _ hmv
    have ed : d = dw := ds_dw_unique hinv2.1 hinv3.1 hst2.symm
    subst d
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e1, e2⟩ := es
    subst sb2 soff2
    have y1 := Option.some.inj (f2.symm.trans raiE)
    have y2 := Option.some.inj (f3.symm.trans raoE)
    have y3 := Option.some.inj (f4.symm.trans hai3)
    have y4 := Option.some.inj (f5.symm.trans hao3)
    subst aInE2 aOE2 aIn2 aOut2
    refine ⟨_, hpd3, ?_⟩
    have hP := htup 0 hlast0 rfl dw sb soff aInE aOE aIn aOut rfl hstrmE raiE raoE rai rao
    by_cases hcnd : (flush.toInt = 4 ∧ aIn = 0) ∧ lenv.toNat = lft.toNat
    · have hl1 : lastv' = 1 := by rw [elast]; simp only [hcnd, and_self, ↓reduceIte]
      rw [hl1]
      have hA := O1 hcnd.1.1 hcnd.1.2 hcnd.2
      have hxE := ds_restXE_of_tailSt hT3
      have hmv0 : mav = 0 := ds_mav0 hinv3 (ds_restX_of_tailSt hT3) hmv
      have hbsss : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" =
          (readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast := by
        rw [hbs3, hss3]
        have e := hcnd.2
        simp only [Option.map_some, Option.some.injEq]
        omega
      refine ⟨fun h => absurd h (by decide), fun _ => ⟨hmv0, hsym3, hbsss⟩, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ _ _ hs => absurd rfl (hxE.2 _ hs).2,
        fun _ _ h => absurd h (by decide),
        fun _ => ds_ao_zero aOut bvN lenv.toNat pd' hA hpd', fun _ => hcnd.1.1, fun h => absurd h (by decide),
        fun h0 h5 => ⟨?_, fun h => absurd h (by decide), fun _ h => absurd h (by decide)⟩⟩
      rcases Nat.lt_or_ge (deflateEmitTuple prog.tags m3 dw aIn flush.toInt).1
          (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).1 with hlt | hge
      · exact Or.inl hlt
      · refine Or.inr ⟨ds_le3 _ _ _ _ key hP.1 hge, ?_⟩
        simp only [deflateEmitTuple, hsym3, Option.getD_some]
        exact Nat.zero_le _
    · have hl0 : lastv' = 0 := by rw [elast]; simp only [hcnd, ↓reduceIte]
      rw [hl0]
      have hlen1 := ds_emit_len bvN pbs wsz aIn lft.toNat hv.toNat mbk.toNat lenv.toNat flush.toInt hbv8 hw0
        hpbs8 ehv embk elen hcond hcnd
      have hlt : (deflateEmitTuple prog.tags m3 dw aIn flush.toInt).1 <
          (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).1 := ds_lt3 _ _ _ _ key hP.1 hlen1
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ hne => by omega, fun _ _ h => absurd h (by decide), fun _ _ _ _ => Or.inl hlt,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
        fun _ _ => ⟨Or.inl hlt, fun _ => ⟨Or.inr (Or.inl hlt), fun _ _ _ => Or.inl hlt⟩,
        fun _ h => absurd h (by decide)⟩⟩
      rcases O2 with h | ⟨h1, h2⟩
      · exact Or.inl (ds_ao_zero aOut bvN lenv.toNat pd' h hpd')
      · right; exact ⟨h1, h2⟩

end Zlib.Proof
