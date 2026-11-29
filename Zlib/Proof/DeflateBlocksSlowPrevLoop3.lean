import Zlib.Proof.DeflateBlocksSlowPrevLoop2

/-!
# `deflate_slow` prev-match arm tail: `match_available = 0; match_length = MIN_MATCH-1; strstart++;`
(`Zlib.Proof.DeflateBlocksSlowPrevLoop3`)

Reduces H2's `dbH2_PrevTailVCS` to `dbH2_PrevFlushVCS` (the final `if (bflush) FLUSH_BLOCK(s, 0)` and the
emission / invariant glue back to the loop head).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- `s->fld = 0` on an `int` field of the state. -/
theorem dbH2_vc_assign_i32_zero
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .int .i32))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .i32) = some (.int .i32 0) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) (.lit 0)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .int .i32)
      (k := .i32) (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)))
      rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  rw [hwr]; exact hk m' hbm (by rw [hrd1]; rfl)

def dbH2_mlStmt : AnnStmt :=
  .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1)))

def dbH2_ssInc : AnnStmt := .expr (.incDec .postInc ((CExpr.var "s").arrow "strstart"))

def dbH2_flushIf (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match dbH2_rest5 prog gEnv m0 os0 insInv insMeas with
  | [_, _, c] => c
  | _ => .nop

theorem dbH2_rest4hd_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbH2_rest4hd prog gEnv m0 os0 insInv insMeas =
      .expr (.assign .eq ((CExpr.var "s").arrow "match_available") (.lit 0)) := rfl

theorem dbH2_rest5_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbH2_rest5 prog gEnv m0 os0 insInv insMeas =
      [dbH2_mlStmt, dbH2_ssInc, dbH2_flushIf prog gEnv m0 os0 insInv insMeas] := rfl

/-- Narrowed: `if (bflush) FLUSH_BLOCK(s, 0)` and the glue back to the loop head, after the loop and the
three field writes (`match_available = 0`, `match_length = 2`, `strstart++`). -/
def dbH2_PrevFlushVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m7 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk7, m7.blocks pbufBid = some pblk7 →
      pblk7.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss pm) % 256)) ∧
      pblk7.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss pm) / 256)) ∧
      pblk7.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L) (SymState.mk s1.regs s1.stack m12 s1.os)
      [dbH2_flushIf prog gEnv m0 os0 (dbH2_insInv prog) (dbH2_insMeas prog.tags)]

theorem dbH2_prevTail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hF : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    dbH2_PrevTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex
  have hok := internalStateLayoutOK_of_init h
  have hFa' := hFa
  obtain ⟨_, hs_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨sblk, hsb, _, hrw, hsz, hba⟩, _⟩ := hFa'
  obtain ⟨sblk7, hsb7, hms7, _⟩ := htbm.blk1Rel sblk hsb
  obtain ⟨sblk8, hsb8, hms8, _⟩ := hbm8.blkRel sblk7 hsb7
  obtain ⟨sblk9, hsb9, hms9, _⟩ := hbm9.blkRel sblk8 hsb8
  obtain ⟨hstk1, hos1, _, hreg1, hrR, stB', hb', pb', hs', ws', c0, j0, hblk0, pblk0, hsL, _, _, hss1, _, hfr1, _⟩ := hex
  have hsM : (dbH2_rM MI r' bfv).lookup "s" = some (.ptr stBid 0, huffSPtrTy) := by
    unfold dbH2_rM
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have est : stB' = stBid := by
    have e := hsL.symm.trans hsM
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq] at e
    exact e.1.1
  subst est
  obtain ⟨sblk1, hsb1, hms1, _⟩ := hfr1.2.2 sblk9 hsb9
  have hs_r1 : s1.regs.lookup "s" = some (.ptr stB' 0, huffSPtrTy) := (hreg1 "s" (by decide)).trans hsM
  obtain ⟨hss32, hss1_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss1
  have hss1_rd : Sem.readVal prog.tags s1.mem stB' (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c0 + j0))) := by simpa [Sem.readVal, CTy.unqual] using hss1_t
  have hrw1 : sblk1.perm = .rw := hms1.2.2.1.trans (hms9.2.2.1.trans (hms8.2.2.1.trans (hms7.2.2.1.trans hrw)))
  have hsz1 : 5968 ≤ sblk1.size := by rw [hms1.1, hms9.1, hms8.1, hms7.1]; exact hsz
  have hba1 : sblk1.baseAddr.toNat % 8 = 0 := by
    rw [hms1.2.2.2.2, hms9.2.2.2.2, hms8.2.2.2.2, hms7.2.2.2.2]; exact hba
  obtain ⟨r1, stk1, mm1, os1⟩ := s1
  dsimp only at hstk1 hos1 hreg1 hs_r1 hss1_rd hsb1 hrw1 hsz1 hba1 ⊢
  rw [dbH2_rest4hd_shape, dbH2_rest5_shape, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine dbH2_vc_assign_i32_zero (fld := "match_available") (off := 168) hs_r1
    (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl) (by decide) (by decide)
    hsb1 hrw1 hsz1 hba1 (fun m10 hbm10 hrd10 => ?_)
  dsimp only
  obtain ⟨sB, hsB, hmB, _⟩ := hbm10.blkRel sblk1 hsb1
  rw [vcStmtListGen_cons_mk]; unfold dbH2_mlStmt; rw [vcStmtGen_expr_mk]
  refine vc_stField_assign_gen (tn := "uInt") (off := 160) (w := BitVec.ofNat 32 2)
    (v := Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)) -
      BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) hs_r1
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsB (hmB.2.2.1.trans hrw1) (by rw [hmB.1]; exact hsz1)
    (by rw [hmB.2.2.2.2]; exact hba1) (by first | rfl | decide)
    (fun Kr hKr => by
      rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl]
      exact ⟨fun _ => by decide, hKr _⟩)
    (fun m11 hbm11 hrd11 => ?_)
  dsimp only
  obtain ⟨sC, hsC, hmC, _⟩ := hbm11.blkRel sB hsB
  have hss11 : Sem.readVal prog.tags m11 stB' (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c0 + j0))) := by
    rw [hbm11.readVal_nat_unchanged hsB (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm10.readVal_nat_unchanged hsb1 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss1_rd
  rw [vcStmtListGen_cons_mk]; unfold dbH2_ssInc; rw [vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 (c0 + j0)) hs_r1
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsC (hmC.2.2.1.trans (hmB.2.2.1.trans hrw1)) (by rw [hmC.1, hmB.1]; exact hsz1)
    (by rw [hmC.2.2.2.2, hmB.2.2.2.2]; exact hba1) hss11 (fun m12 hbm12 hrd12 => ?_)
  dsimp only
  exact hF K L s0 r r' m m3 m5 m6 os n stB' flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv ⟨r1, stk1, mm1, os1⟩ (c0 + j0) m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv
    hbm8 hrd8 hbm9 hrd9
    ⟨hstk1, hos1, by assumption, hreg1, hrR, stB', hb', pb', hs', ws', c0, j0, hblk0, pblk0, hsL, by assumption,
      by assumption, hss1, by assumption, hfr1, by assumption⟩
    hss1_rd hbm10 hrd10 hbm11 hrd11 hbm12 hrd12

/-- `deflate_slow` with the concrete insert-loop annotation; the prev-match arm reduced to its loop VC
and its final flush / glue. -/
noncomputable def dbH2_deflateSlowSpec3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hLoop : dbH2_PrevLoopVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbH2_deflateSlowSpec2 h userExt hH hfw hLmEff hDist hLoop (dbH2_prevTail_of h userExt _ _ _ _ hFl) hMa hLv hI2 hA2

end Zlib.Proof
