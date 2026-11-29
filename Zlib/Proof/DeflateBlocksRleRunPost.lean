import Zlib.Proof.DeflateBlocksFieldAssign

/-!
# `deflate_rle`: `match_length = MAX_MATCH - (uInt)(strend - scan)` and the clamp
(`Zlib.Proof.DeflateBlocksRleRunPost`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem bv32_ofInt_sub_rl (a b : Int) :
    BitVec.ofInt 32 a - BitVec.ofInt 32 b = BitVec.ofInt 32 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  first
  | simp only [BitVec.toInt_sub, BitVec.toInt_ofInt, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  | (rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
     simp [Int.bmod_sub_bmod, Int.sub_bmod_bmod])

theorem rl_mlval {ss i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 256) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits
        (valIntNum IntKind.i64 (BitVec.ofInt 64 (((ss + 258 : Nat) : Int) - ((ss + 2 + i : Nat) : Int)))))) =
      BitVec.ofNat 32 (i + 2) := by
  have e1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258) = 258 := by decide
  have e2 : valIntNum IntKind.i64 (BitVec.ofInt 64 (((ss + 258 : Nat) : Int) - ((ss + 2 + i : Nat) : Int))) =
      ((256 - i : Nat) : Int) := by
    rw [i64_val_fb (by omega) (by omega)]; omega
  have e3 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits ((256 - i : Nat) : Int)) = ((256 - i : Nat) : Int) := by
    show ((BitVec.ofInt 32 ((256 - i : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, e3]
  show BitVec.ofInt 32 258 - BitVec.ofInt 32 ((256 - i : Nat) : Int) = _
  rw [bv32_ofInt_sub_rl, show (258 : Int) - ((256 - i : Nat) : Int) = ((i + 2 : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

theorem rleRunPostVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    RleRunPostVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 r m ma os n look ss i stBid wb flush v0 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hwin hi1 hi2 hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hmid0 := hmid
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', hl2', hpre, _, _, _, ⟨⟨ssH, hwH, rssH, rhwH, hhw⟩, _⟩, hty⟩ := hmid0
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hpre rssH rhwH hty
  have essH : ssH = ss := Option.some.inj (rssH.symm.trans hss)
  subst essH
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wbk, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wbk] at hwb'; cases hwb'
  have ewb := hwin.symm.trans w10
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at ewb
  subst ewb
  have ehw : hwS = hwH := Option.some.inj (q15.symm.trans rhwH)
  have ess : ssS = ssH := Option.some.inj (q5.symm.trans hss)
  subst ehw ess
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hwbA : ma.blocks dw.winBid = some wblk := (hbm.otherEq _ (fun e => hnd.1.1 e.symm)).trans wbk
  obtain ⟨u1, hu1⟩ := wbytes (ssS) (by omega)
  obtain ⟨u2, hu2⟩ := wbytes (ssS + 1) (by omega)
  obtain ⟨u3, hu3⟩ := wbytes (ssS + 2) (by omega)
  obtain ⟨v1, hv1⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu1
  obtain ⟨v2, hv2⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu2
  obtain ⟨v3, hv3⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu3
  -- scratch registers
  have hr0s : (rleRegs0S dw.stBid flush).lookup "scan" = some (.undef, rleBytePtrTyS) := rfl
  have hr0p : (rleRegs0S dw.stBid flush).lookup "prev" = some (.undef, .typedef "uInt" (.int .u32)) := rfl
  obtain ⟨vS, tS, _, hS1, hS2⟩ := hty "scan" (by decide)
  obtain ⟨vP, tP, _, hP1, hP2⟩ := hty "prev" (by decide)
  rw [hr0, hr0s] at hS2; rw [hr0, hr0p] at hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at hS2 hP2
  obtain ⟨_, rfl⟩ := hS2; obtain ⟨_, rfl⟩ := hP2
  dsimp only at hS1 hP1
  have hr0e : (rleRegs0S dw.stBid flush).lookup "strend" = some (.undef, rleBytePtrTyS) := rfl
  obtain ⟨vE, tE, _, hE1, hE2⟩ := hty "strend" (by decide)
  rw [hr0, hr0e] at hE2
  simp only [Option.some.injEq, Prod.mk.injEq] at hE2
  obtain ⟨_, rfl⟩ := hE2
  dsimp only at hE1
  obtain ⟨sblk0, hsb0, _⟩ := hinv.1.2.1
  have hrfA : ∀ fld, fld ≠ "match_length" →
      readField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hfne
    refine hbm.readField?_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP => ?_)
    subst hname
    have := List.all_eq_true.mp ml_untouched_bl fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h1 | h1) | h1
    · exact hfne h1
    · omega
    · omega
  have hwinA := (hrfA "window" (by decide)).trans w10
  have hssA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hrfA _ (by decide)]; exact q5
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssA
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hSr := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1)) hS1
  have hPr := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hP1
  have hR0p := RegEnv.lookup_set_eq (nty := (.typedef "uInt" (.int .u32))) (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) hPr
  have hR0s := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "scan" by decide)).trans hSr
  have hR1s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1)) hR0s
  have hR2s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1 + 1)) hR1s
  have hR3s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) hR2s
  have hR1p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR0p
  have hR2p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR1p
  have hR3p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR2p
  have hSre := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hE1
  have hR0e := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "strend" by decide)).trans hSre
  have hR1e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR0e
  have hR2e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR1e
  have hR3e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR2e
  have hSrs := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hs_r
  have hR0ss := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "s" by decide)).trans hSrs
  have hR1ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR0ss
  have hR2ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR1ss
  have hR3ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR2ss
  have hE4 := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) hR3e
  have hS4 := (RegEnv.lookup_set_ne _ (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) rleBytePtrTyS
    (show "strend" ≠ "scan" by decide)).trans hR3s
  have hss4 := (RegEnv.lookup_set_ne _ (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) rleBytePtrTyS
    (show "strend" ≠ "s" by decide)).trans hR3ss
  have hPe := (rl_setS_lookup_ne (wb := dw.winBid) (a := ssS + 2 + i) (show "scan" ≠ "strend" by decide)).trans hE4
  have hPs := rl_setS_lookup_scan (wb := dw.winBid) (a := ssS + 2 + i) hS4
  have hPss := (rl_setS_lookup_ne (wb := dw.winBid) (a := ssS + 2 + i) (show "scan" ≠ "s" by decide)).trans hss4
  obtain ⟨sA, hsA, hmA, _⟩ := hbm.blkRel sblk0 hsb0
  obtain ⟨_, hsb0', _, hrw0, hsz0, _⟩ := hinv.1.2.1
  rw [hsb0] at hsb0'; cases hsb0'
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hlkA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    unfold readNatField? at hlk ⊢; rw [hrfA _ (by decide)]; exact hlk
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlkA
  rw [vcStmtListGen_cons_mk, rleMlAssign_shape, vcStmtGen_expr_mk]
  refine vc_stField_assign_u32_gen (fld := "match_length") (off := 160) (w := BitVec.ofNat 32 (i + 2)) hPss
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsA (hmA.2.2.1.trans hrw0) (by rw [hmA.1]; exact hsz0) (by rw [hmA.2.2.2.2]; exact hba0)
    (fun Kr hKr => ?_) (fun ma2 hbm2 hrd2 => ?_)
  · rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk,
      hPe, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_var_mk, hPs, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [rleBytePtrTyS, CTy.decay]
    refine rl_vcBinary_ptrDiff (x := ssS + 258) (y := ssS + 2 + i) hwbA (by omega) (by omega) (by omega) ?_
    refine vcCast_int_pure (k2 := .u32) rfl ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
    rw [show IntKind.i32.usualArith .u32 = .u32 from rfl]
    refine ⟨fun hc => absurd hc (by decide), ?_⟩
    rw [rl_mlval hi1 hi2]
    exact hKr _
  · try dsimp only
    have hrfB : ∀ (mA mB : Mem) (sb0 : Block), mA.blocks dw.stBid = some sb0 →
        BlkMut mA mB dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4) → ∀ fld, fld ≠ "match_length" →
        readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld := by
      intro mA mB sb0 hsbA hbmAB fld hfne
      refine hbmAB.readField?_unchanged hok hcs hsbA (fun fd hmem hname j hj hP => ?_)
      subst hname
      have := List.all_eq_true.mp ml_untouched_bl fd hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h1 | h1) | h1
      · exact hfne h1
      · omega
      · omega
    have hlk_rf2 := (hrfB ma ma2 sA hsA hbm2 "lookahead" (by decide)).trans hlk_rf
    have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd2 (by omega)
    obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
    -- the post-scan register file, mid state at `m`
    have hm0 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1)) hmid (by decide) (by decide) (by decide) hS1
    have hm1 := huffMidS_setScratch (v := .int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) hm0
      (by decide) (by decide) (by decide) hPr
    have hm2 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1)) hm1 (by decide) (by decide) (by decide) hR0s
    have hm3 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1 + 1)) hm2 (by decide) (by decide) (by decide)
      hR1s
    have hm4 := huffMidS_setScratch (v := rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) hm3 (by decide) (by decide)
      (by decide) hR2s
    have hm5 := huffMidS_setScratch (v := Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) hm4 (by decide) (by decide)
      (by decide) hR3e
    have hm6 := huffMidS_setScratch (v := Val.ptr dw.winBid (Int64.ofNat (ssS + 2 + i))) hm5 (by decide) (by decide)
      (by decide) hS4
    have hbm02 : BlkMut m ma2 dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4) :=
      (hbm.trans hbm2).mono (fun j hj => by rcases hj with h | h <;> exact h)
    rw [vcStmtListGen_singleton_mk, rleClamp_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hPss (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hml_rf ?_
    refine vcExprR_arrow_readField?_schema hok hPss (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk_rf2 ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl (i + 2) (by omega), u32_rt_bl look hlk32]
    refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
    · have hgt : look < i + 2 := by unfold Sem.cmpOrd at hc; simp at hc; omega
      obtain ⟨sA2, hsA2, hmA2, _⟩ := hbm2.blkRel sA hsA
      rw [vcStmtGen_expr_mk]
      refine vc_stField_assign_u32_gen (fld := "match_length") (off := 160) (w := BitVec.ofNat 32 look) hPss
        (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
        hsA2 ((hmA2.2.2.1.trans hmA.2.2.1).trans hrw0) (by rw [hmA2.1, hmA.1]; exact hsz0)
        (by rw [hmA2.2.2.2.2, hmA.2.2.2.2]; exact hba0)
        (fun Kr hKr => vcExprR_arrow_readField?_schema hok hPss (by decide) (by decide) rfl rfl rfl
          (by deflate_schema_field_tac) (by decide) hlk_rf2 (hKr _)) (fun ma3 hbm3 hrd3 => ?_)
      exact hN _ (by simp [rlSetS]) rfl ⟨rfl, m, look, dw.stBid, hl1, hm6,
        (hbm02.trans hbm3).mono (fun j hj => by rcases hj with h | h <;> exact h), hrd3,
        Or.inr ⟨by omega, by omega, look, ssS, hlk, Nat.le_refl _, hss, by omega⟩⟩
    · have hle : i + 2 ≤ look := by unfold Sem.cmpOrd at hc; simp at hc; omega
      exact hN _ (by simp [rlSetS]) rfl ⟨rfl, m, i + 2, dw.stBid, hl1, hm6, hbm02, hrd2,
        Or.inr ⟨by omega, by omega, look, ssS, hlk, hle, hss, by omega⟩⟩

/-- `deflate_rle` with the finished callees; remaining: the match arm. -/
noncomputable def deflateRleSpec_closedAll7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) rleScanInv rleScanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedAll6 h userExt hHdrSmall (rleRunPostVC_holds h userExt _ _ _ _) hM

end Zlib.Proof
