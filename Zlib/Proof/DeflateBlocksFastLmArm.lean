import Zlib.Proof.DeflateBlocksFastLmCall
import Zlib.Proof.DeflateBlocksFastWin

/-!
# `deflate_fast`: from the `longest_match` post to the match-arm state (`Zlib.Proof.DeflateBlocksFastLmArm`)

Proves P1's `dbP1_LmToArm` under two named premises.

**M17 (missing invariant clause, true at runtime).** `FrozenLongestMatchPost` bounds the match
distance `1 ≤ strstart − match_start ≤ MAX_DIST` only when `prev_length < r`; `deflate_fast` never
writes `prev_length`. In zlib `prev_length` is written only by `lm_init`, `deflateResetKeep`,
`deflateSetDictionary` (all to `MIN_MATCH − 1`) and `deflate_slow`. In `deflate_slow`, every path that
leaves `match_available = 0` sets `prev_length` to `0` (the "previous match was better" arm:
`prev_length -= 2; do … while (--prev_length != 0)`), and a `break` with `match_available = 1` is
impossible with `prev_length ≥ 3`: the arm that set `match_available = 1` kept `lookahead ≥ ml − 1 ≥ 2`.
`deflateParams` switches slow → fast only after `deflate(strm, Z_BLOCK)` left `lookahead = 0` and
`strstart = block_start` (else `Z_BUF_ERROR`), and `deflate_fast`'s pre has `match_available = 0`.
So the clause `match_available = 0 → prev_length < MIN_MATCH` holds at every block-function boundary,
but it is not in `DeflateStateInv` (which only bounds `prev_length ≤ 258`). It is stated as the
premise `dbQ3_FastPrevLenClause`, to join the invariant like M11.

**M18 (post lacks a byte-level frame).** `FrozenLongestMatchPost` says only that every *field* other
than `match_start` reads the same, plus `LocalEffect` over the whole state block; `FastAfterLm` needs a
byte-level `BlkMut` over `match_start`'s bytes (176..180). Stated as the premise `dbQ3_LmByteFrame`
(true for the code: `longest_match` writes only `s->match_start`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

/-- M17: `match_available = 0 → prev_length < MIN_MATCH` at the `deflate_fast` pre. -/
def dbQ3_FastPrevLenClause (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os stBid flush, DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] →
    ∀ pl, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3

/-- M18: `longest_match` changes only the bytes of `match_start` in the state block. -/
def dbQ3_LmByteFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 os stBid cm v m4, FrozenLongestMatchPost prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm] (.int .u32 v) m4 os →
    BlkMut m3 m4 stBid (fun i => 176 ≤ i ∧ i < 180)

private theorem dbQ3_ml_untouched {fld : String} (hnf : fld ≠ "match_length") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (160 ≤ fd.off + j ∧ fd.off + j < 160 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp ml_untouched_bl fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

private theorem dbQ3_len_code_bound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) : rlLIdx ml < 286 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  unfold rlLIdx; rw [← hbv_lc_eq]; omega

theorem dbQ3_lmToArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0) :
    dbP1_LmToArm prog gEnv m0 os0 := by
  intro s0 n r m os stBid flush look ss oldHv m3 ws v m4 m5 hctx hnz hws hguard hpost hbm45 hrd5 h3v
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hctx' := hctx
  obtain ⟨hl1, hl2, hr0, hs0, hmid, hhh, hlk, h3, hss, wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH,
    hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH,
    hrdH, hothH⟩ := hctx'
  obtain ⟨_, _, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', _, hpre, _, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre hbf
  have hpre0 := hpre
  have hroomF := hpre.2
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨sblk0, hsb0, _, _, _, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  -- fields at `m3` equal those at `m` (except `ins_h`)
  have fr3 : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    rw [readField?_congr_block _ (hmmH.2.1 _ hnd.1.2.2.1), readField?_congr_block _ (hmmP.2.1 _ hnd.1.2.1)]
    exact hbm.readField?_unchanged hok hcs hsb0 (insh_field_untouched hf)
  have nr3 : ∀ fld, fld ≠ "ins_h" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [fr3 fld hf]
  -- the callee post
  have hpost0 := hpost
  obtain ⟨⟨_, hlib4, sPtrL, curL, strmL, dwL, wsL, ssL, lkL, plL, msL, rL, hargsL, hspL, hretL, _, hmi4, _,
    hwsL, hssL, hlkL, hplL, hmsL, hrle, hr258, hdist, hfld, hfpL, _, _⟩, _⟩ := hpost
  have eS : sPtrL = .ptr dw.stBid 0 := (List.cons.inj hargsL).1.symm
  subst eS
  have eD : dwL.stBid = dw.stBid := by injection hspL with h1 _; exact h1.symm
  have er : rL = v := by injection hretL with _ h2; exact h2.symm
  subst rL
  have nr4 : ∀ fld, fld ≠ "match_start" → readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hfld fld hf]
  have eSS : ssL = ss := Option.some.inj (hssL.symm.trans ((nr3 _ (by decide)).trans hss))
  have eLK : lkL = look := Option.some.inj (hlkL.symm.trans ((nr3 _ (by decide)).trans hlk))
  subst ssL lkL
  have eWS : wsL = ws := Option.some.inj (hwsL.symm.trans ((nr3 _ (by decide)).trans hws))
  subst wsL
  -- prev_length < 3 (M17), hence the distance bound
  have hpl0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "prev_length" = some plL :=
    (nr3 _ (by decide)).symm.trans hplL
  have hpl3 := hPL m os dw.stBid flush' hpre0 plL hpl0
  obtain ⟨hd1, hd2⟩ := hdist (Nat.lt_of_lt_of_le hpl3 h3v)
  -- the invariant core at `m4` (from the callee post)
  have core4 := hmi4.1
  have hne4 := DeflateStateInvCore.stBid_ne_pbufBid core4
  obtain ⟨sblk4, hsb4', hk4, hrw4, hsz4, _⟩ := core4.2.1
  have hsb4 : m4.blocks dw.stBid = some sblk4 := by rw [← eD]; exact hsb4'
  have hba4 : sblk4.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb4' (DeflateStateInvCore.to_structAt_empty h core4).toTypedCell
  rcases core4.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r1, r2, r3, r4, b1, b2, b3, b4, b5,
    r5, hwh, r6, hpbR, hpba, _, hhash, _, _, _, _, ssS, _, lkS, _, _, mlzS, _, _, _, _, hwS, wblk,
    _, _, _, _, q5, _, q7, _, _, q10, _, _, _, _, q15, _, c2, c3, c4, _⟩
  rw [eD] at r2 q5 q7 q10
  have eW2 : wsize = ws := Option.some.inj (r2.symm.trans ((nr4 _ (by decide)).trans hwsL))
  have eS2 : ssS = ss := Option.some.inj (q5.symm.trans ((nr4 _ (by decide)).trans hssL))
  have eL2 : lkS = look := Option.some.inj (q7.symm.trans ((nr4 _ (by decide)).trans hlkL))
  subst wsize ssS lkS
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
  rcases core4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn4, se4, _, _, _, _, _, _, pblk4,
     hlb4, _, _, _, _, hsymBuf_f, hsn4, hse4, _, _, _, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp4, hpk4, hprw4, hpsz4, _, _, _⟩
  rw [eD] at hsn4 hse4 hlb4 hsymBuf_f
  -- room from the loop-head extra at `m`
  obtain ⟨_, stB3, fl3, hargs3, hx⟩ := hpre0
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  have hroom : sn4 + 3 ≤ se4 := by
    refine hx.2.1 sn4 se4 ?_ ?_
    · exact (nr3 _ (by decide)).symm.trans ((nr4 _ (by decide)).symm.trans hsn4)
    · exact (nr3 _ (by decide)).symm.trans ((nr4 _ (by decide)).symm.trans hse4)
  -- symbol-tree reads at `m4`
  have hsym4 : DeflateSymTreeInv prog.tags m4 dwL := core4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [DeflateSymTreeInv] at hsym4
  rcases hsym4 with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, _, _, hlt_rd0, hdt_rd0, _⟩
  rw [eD] at hlb_s hsn_s hlt_rd0 hdt_rd0
  rw [hlb4, Option.some.injEq] at hlb_s; subst lb_s
  rw [hsn4, Option.some.injEq] at hsn_s; subst sn_s
  have hlidx := dbQ3_len_code_bound h h3v hr258
  have hdc := fdDCode_lt h hd1 (by omega)
  have hL_le := symLtreeFreq_le_bl pb_s litBuf (sn4 / 3) (rlLIdx v.toNat)
  have hD_le := symDtreeFreq_le_bl pb_s litBuf (sn4 / 3) (fdDCode (ss - msL))
  -- `m4 → m5`
  have fr5 : ∀ fld, fld ≠ "match_length" → readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hbm45.readField?_unchanged hok hcs hsb4 (dbQ3_ml_untouched hf)
  have nr5 : ∀ fld, fld ≠ "match_length" → readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [fr5 fld hf]
  have rv5 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ (160 ≤ off + j ∧ off + j < 160 + 4)) →
      Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbm45.readVal_nat_unchanged hsb4 hlt hd
  obtain ⟨sblk5, hsb5, hms5, _⟩ := hbm45.blkRel sblk4 hsb4
  have hp5 : m5.blocks dwL.pbufBid = some pblk4 := (hbm45.otherEq _ (fun e => hne4 (by rw [eD, e]))).trans hp4
  have hsymBuf4 : Sem.readVal prog.tags m4 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dwL.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  have hmlN : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_length" = some v.toNat :=
    readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
      (by rw [hrd5, BitVec.ofNat_toNat, BitVec.setWidth_eq]) v.isLt
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hA : msL + 1 ≤ ss := by omega
  have hB : ss - msL ≤ 32768 := by have := hpw; omega
  have hC : ss + v.toNat < 2 ^ 32 := by
    have h1 : v.toNat ≤ look := hrle
    have h2 := c2
    have h3 := b5
    have h4 := hpw
    have h5 := eW2
    have h6 : (2 : Nat) ^ 15 = 32768 := rfl
    first | omega | (trace_state; omega)
  refine ⟨dwL.pbufBid, mlzS, sn4, se4, litBuf,
    symLtreeFreq pb_s litBuf (sn4 / 3) (rlLIdx v.toNat), symDtreeFreq pb_s litBuf (sn4 / 3) (fdDCode (ss - msL)), msL,
    ⟨r, m, flush, look, oldHv, m3, hctx, rfl, rfl,
      ((hBF m3 os dw.stBid _ v m4 hpost0).trans hbm45).mono (fun i hi => by
        rcases hi with hi | hi
        · exact Or.inr hi
        · exact Or.inl hi)⟩, ?_⟩
  refine ⟨(RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r,
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans ((hregs _ (by decide)).trans (by rw [hr0]; rfl)),
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans ((hregs _ (by decide)).trans (by rw [hr0]; rfl)),
    ⟨vbf, (RegEnv.lookup_set_ne r _ _ (by decide)).trans hbf⟩,
    hbm45.libGlobalsOk hsb4 hk4 hlib4, hmlN,
    (nr5 _ (by decide)).trans q5, (nr5 _ (by decide)).trans hmsL, (nr5 _ (by decide)).trans q7,
    (nr5 _ (by decide)).trans q10, (nr5 _ (by decide)).trans hsn4, (nr5 _ (by decide)).trans hse4,
    hroom, h3v, hr258, hrle, hA, hB, hC, fun e => hne4 (by rw [eD, e]),
    ⟨sblk5, hsb5, hms5.2.2.2.1.trans hk4, hms5.2.2.1.trans hrw4, by rw [hms5.1]; exact hsz4,
      by rw [hms5.2.2.2.2]; exact hba4⟩,
    ⟨pblk4, hp5, hpk4, hprw4, by omega, by omega⟩, ?_, ?_, by omega, ?_, by omega⟩
  · rw [hbm45.readVal_unchanged hsb4 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]
    exact hsymBuf4
  · rw [Nat.add_zero, rv5 _ _ (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlt_rd0 _ hlidx
  · rw [Nat.add_zero, rv5 _ _ (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hdt_rd0 _ hdc

/-- `FastLmPathVCS` with `dbP1_LmToArm` discharged under the M17 / M18 premises. -/
theorem dbQ3_fastLmPath_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hP : dbP1_LmPreObl prog gEnv m0 os0)
    (hM : FastMatchArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hL : dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FastLmPathVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas :=
  dbP1_fastLmPath_of h userExt ffw ftfb ffp flm hP (dbQ3_lmToArm h hPL hBF) hM hL

/-- `deflate_fast` with the `longest_match` path reduced to the M17 / M18 premises, the
`LongestMatchPre2` obligation, the insert loop, the mid-loop window bound and the literal arm after
the call. -/
noncomputable def dbB2_deflateFastSpec_closedAll9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hP : dbP1_LmPreObl prog gEnv m0 os0)
    (hLoop : FastInsLoopVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hHW : dbP2_MidHW prog gEnv m0 os0)
    (hL : dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll7 h userExt hHdrSmall insInv insMeas
    (dbQ3_fastLmPath_of h userExt _ _ _ _ hPL hBF hP
      (fastMatchArm_of2 h userExt _ _ _ _ hLoop (dbP2_fastNoInsWin h hHW) (fastNoInsGlue_holds h)) hL) h3

end Zlib.Proof
