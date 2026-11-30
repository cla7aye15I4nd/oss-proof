import Zlib.Proof.Deflate.Blocks.Fast.MatchGlue

/-!
# `deflate_fast` match arm: window / hash facts for the no-insert path, and M14
(`Zlib.Proof.DeflateBlocksFastWin`)

**M14 resolved.** `UPDATE_HASH` after `strstart += match_length` reads `window[strstart_old + ml + 1]`
with `ml ≤ lookahead`, `ml ≤ 258`. The local `HWOk` (`strstart + 259 ≤ high_water`) is one byte short for
`ml = 258`. The correct local clause is `dbP2_HWOk2`: `2 ≤ lookahead → strstart + 260 ≤ high_water`.
It is derivable without new frozen clauses:
* after `fill_window`, `FillWindowPostBase` gives `strstart + 263 ≤ window_size` and
  `min window_size (strstart + lookahead + 258) ≤ high_water` (`dbP2_hwOk2_of_fill`);
* without a fill (`lookahead ≥ MIN_LOOKAHEAD = 262`), `strstart + lookahead ≤ high_water` from the
  invariant gives it (`dbP2_hwOk2_of_pre`).
So `HWOk` inside `HuffMidS` should be replaced by `dbP2_HWOk2` (both bridging lemmas are below); here it
is taken as the named premise `dbP2_MidHW` on the mid-loop state.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- The corrected `high_water` margin (M14). -/
def dbP2_HWOk2 (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∀ ss look hw,
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw →
    2 ≤ look → ss + 260 ≤ hw

theorem dbP2_hwOk2_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h260 : 260 ≤ look) : dbP2_HWOk2 prog.tags m stBid := by
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  intro ss' look' hw' hss hlk' hhw _
  have a1 := Option.some.inj (q7.symm.trans hlk)
  have a2 := Option.some.inj (q5.symm.trans hss)
  have a3 := Option.some.inj (q15.symm.trans hhw)
  have a4 := Option.some.inj (hlk.symm.trans hlk')
  omega

theorem dbP2_hwOk2_of_fill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m1 : Mem}
    {os os1 : OSState} {stBid : BlockId}
    (hpo : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os1) :
    dbP2_HWOk2 prog.tags m1 stBid := by
  rcases hpo with ⟨⟨⟨_, _, _, sP, strmP, sb, soff, dw, nI, nI', aI, aI', lk, lk', hargs, hsp, hstrm,
    _, _, _, _, _, _, _, _, _, r_lk', _, _, _, _, _, _, _, ⟨str1, hw1, ws, k1, k2, k3, k4, k5, k6⟩, _⟩, _⟩, _⟩
  subst hsp hstrm
  have hst : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e; exact e.symm
  subst hst
  intro ss look hw hss hlk hhw h2
  have a1 := Option.some.inj (r_lk'.symm.trans hlk)
  have a2 := Option.some.inj (k1.symm.trans hss)
  have a3 := Option.some.inj (k2.symm.trans hhw)
  subst a1 a2 a3
  omega

/-- Named premise: the mid-loop state carries the corrected margin. -/
def dbP2_MidHW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    dbP2_HWOk2 prog.tags m stBid

theorem dbP2_fastNoInsWin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hHW : dbP2_MidHW prog gEnv m0 os0) :
    FastNoInsWinObl prog gEnv m0 os0 := by
  intro s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv hpre8
  obtain ⟨⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrE, hlook0, hbm34⟩, hA⟩, hMid, hbfv_prop, _, hbm68, hss8, hml8⟩ :=
    hpre8
  subst look0
  obtain ⟨hs_r4, _, _, _, _, rml4, rss4, rms4, rlk4, _, rsn4, rse4, hroom4, h3, h258, hmllk, hms1, hdist, hssml,
    hne4, _, hpbB4, hsym4, hrdL4, hL, hrdD4, hD⟩ := hA
  obtain ⟨m5, htbm45, hsn5, hrdL5, hrdD5, hbytes5, hbm56, hlk6⟩ := hMid
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3C, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨lookM, hlk, hlk1⟩, hmeas, _, htyM, -⟩ :=
    id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have elkM : lookM = look := Option.some.inj (hlk.symm.trans hlkC)
  subst lookM
  have hs_r : rI.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, rsym, r7, r8, _, _, _, _, _, _, k1, k2, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hssC)
  subst ess
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3C
    rw [← this]; exact q13
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  -- `m4` values equal the `m` values
  have hun4 : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    have hfi : fld ≠ "ins_h" := fun e => hf (by rw [e]; decide)
    unfold readNatField?
    rw [hbm34.readField?_unchanged hok hcs hsA (insml_field_untouched hf),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have esn : snS = sn := Option.some.inj (r7.symm.trans ((hun4 _ (by decide)).symm.trans rsn4))
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hun4 _ (by decide)).symm.trans rse4))
  subst esn ese
  have hpb3 : m3.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
  have hsymm : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsym4' := hsym4
  rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl] at hsym4' hsymm
  rw [hbm34.readVal_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_ptr] at hj; omega),
    hfr.readVal_st hsb0 (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega), hsymm] at hsym4'
  simp only [Option.some.injEq, Val.ptr.injEq] at hsym4'
  obtain ⟨epbuf, elb⟩ := hsym4'
  subst epbuf
  have elb' : lbS = litBuf := by
    obtain ⟨_, _, _, _, _, hlim4⟩ := hpbB4
    have := congrArg Int64.toInt elb
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), TreesBuild.int64_ofNat_toInt _ (by omega)] at this
    exact_mod_cast this
  subst elb'
  -- window / hash facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsW, _, winSizeW, _, rwsW, _, _, _, _, _, _, b5W,
    r5W, hwhW, _, _, _, _, _, _, _, _, _, ssW, _, lkW, _, _, _, _, _, _, _, hwW, wblkW,
    _, _, _, _, q5W, _, q7W, _, _, _, _, _, _, _, q15W, _, _, c3W, _, _, _, _, _, _, _, _, _, hwbW, hwbytesW⟩
  have e5W : ssW = ssS := Option.some.inj (q5W.symm.trans q5)
  have e7W : lkW = look := Option.some.inj (q7W.symm.trans hlk)
  subst ssW lkW
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwhW
  rw [hwbW, Option.some.injEq] at hwb'; subst hwb'
  have hHW2 := hHW s0 n rI m os dw.stBid hl1 hmid ssS look hwW q5 hlk q15W (by omega)
  obtain ⟨hlidx_eq, hlidx⟩ := rlLIdx_eq h3 h258
  have hlc573 : rlLIdx ml < 573 := Nat.lt_trans hlidx (by decide)
  have hd1 : 1 ≤ ssS - ms := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hms1)
  have hdc30 : fdDCode (ssS - ms) < 30 := fdDCode_lt h hd1 hdist
  have hdc61 : fdDCode (ssS - ms) < 61 := Nat.lt_trans hdc30 (by decide)
  have T := ((TwoBlkMut.of_blkMut1 hne hbm34).trans htbm45).trans
    ((TwoBlkMut.of_blkMut1 hne hbm56).trans (TwoBlkMut.of_blkMut1 hne hbm68))
  have Tt : TwoBlkMut m3 m8 dw.stBid dw.pbufBid (GlueMod (rlLIdx ml) (fdDCode (ssS - ms)))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    T.mono (fun i hi => by
        unfold GlueMod
        rcases hi with (h1 | h1 | h1 | h1) | h1 | h1 <;> omega)
      (fun i hi => by rcases hi with (h1 | h1) | h1 | h1 <;> first | exact h1.elim | exact h1)
  have hrf8 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree",
      "ins_h", "match_start"] : List String) →
      readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    have hfi : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    rw [Tt.readField?1_unchanged hok hcs hsA (fun fd hmem hname j hj => glue_field_untouched hlc573 hdc61 hnf fd hmem hname j hj),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have hwin8 : m8.blocks dw.winBid = m.blocks dw.winBid :=
    (Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1)
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have ews : wsW = wsize := Option.some.inj (rwsW.symm.trans rws)
  have hbig : ssS + ml + 2 < 2 ^ 32 := by
    have h1 : ssS + ml + 2 ≤ hwW := by omega
    have h2 : hwW ≤ 2 * 2 ^ wbits := by rw [← wb3, ← ews, ← b5W]; exact c3W
    have h3 : 2 * 2 ^ wbits ≤ 2 * 2 ^ 15 := Nat.mul_le_mul_left 2 hpw
    have h4 : (2 : Nat) * 2 ^ 15 < 2 ^ 32 := by decide
    omega
  refine ⟨dw.winBid, wblkW, hshS, hmS, (hrf8 _ (by decide)).trans r5W, hwin8.trans hwbW, by omega,
    hwbytesW _ (by omega), hwbytesW _ (by omega), ?_, Nat.le_trans g6 g2, ?_, hbig, Ne.symm hnd.1.1⟩
  · unfold readNatField?; rw [hrf8 _ (by decide)]; exact f5
  · unfold readNatField?; rw [hrf8 _ (by decide)]; exact hhm

end Zlib.Proof
