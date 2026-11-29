import Zlib.Proof.DeflateBlocksSlowFinal

/-!
# `deflate_slow` prev-match arm: `prev_length -= 2` (`Zlib.Proof.DeflateBlocksSlowPrevLoop`)

Reduces G4's `dbG4_PrevLoopVCS` to `dbH2_PrevLoop2VCS` (the insert loop, `match_available = 0`,
`match_length = 2`, `strstart++`, the flush), proving the `prev_length -= 2` statement (an `int`
literal right-hand side, computed in `uInt`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- `2` as computed for the `uInt` subtraction `prev_length -= 2`. -/
def dbH2_w2 : BitVec 32 := BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2))

/-- `s->fld -= <int literal 2>` on a `uInt` field of the state. -/
theorem dbH2_vc_subEq_lit2
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {old : BitVec 32}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hold : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 old))
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (old - dbH2_w2)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .subEq (.arrow (.var "s") fld) (.lit 2)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  rw [show Sem.readVal prog.tags m stBid (Int64.ofNat off) (CTy.typedef "uInt" (CTy.int IntKind.u32)) =
    some (.int .u32 old) from hold]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [bv_u32_rt_fc old]
  refine vcCast_of_pure (rv := .int .u32 (old - dbH2_w2)) (fa_pure_uInt _) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (old - dbH2_w2) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

/-- Narrowed: the rest of the prev-match arm after `prev_length -= 2` (insert loop, `match_available = 0`,
`match_length = 2`, `strstart++`, the flush), from G4's facts plus the `prev_length` write `m8 → m9`. -/
def dbH2_PrevLoop2VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits),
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
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L)
      (SymState.mk (RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
        "bflush" (.int .i32 bfv) (.int .i32)) [] m9 os)
      (dbG4_armRest3 prog gEnv m0 os0 insInv insMeas)

theorem dbH2_prevLoop_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hL : dbH2_PrevLoop2VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbG4_PrevLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI m7 m8 bfv
    hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8
  have hok := internalStateLayoutOK_of_init h
  have hFa' := hFa
  obtain ⟨_, hs_r, _, _, _, r_pl, _, _, _, _, h258, _, _, _, _, _, _,
    ⟨sblk, hsb, _, hrw, hsz, hba⟩, _⟩ := hFa'
  obtain ⟨sblk7, hsb7, hms7, _⟩ := htbm.blk1Rel sblk hsb
  obtain ⟨sblk8, hsb8, hms8, _⟩ := hbm8.blkRel sblk7 hsb7
  have hlidx : rlLIdx ml < 286 := by
    obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
    obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
    unfold rlLIdx; rw [← hbv_lc_eq]; omega
  have hpl6 : Sem.readVal prog.tags m6 stBid (Int64.ofNat 184) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 ml)) := by
    have := readVal_of_readField?_schema hok rfl (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) r_pl
    simpa using this
  have hpl8 : Sem.readVal prog.tags m8 stBid (Int64.ofNat 184) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 ml)) := by
    rw [hbm8.readVal_nat_unchanged hsb7 (by omega) (fun j hj hP => by
        rw [← sizeofTy_unqual] at hj; dsimp only [CTy.unqual] at hj; rw [sizeofTy_int] at hj
        dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsb (by omega) (fun j hj hP => by
        rw [← sizeofTy_unqual] at hj; dsimp only [CTy.unqual] at hj; rw [sizeofTy_int] at hj
        dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hpl6
  let rM := RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
    "bflush" (.int .i32 bfv) (.int .i32)
  have hs_rM : rM.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ (SymState.mk rM [] m8 os) _
  rw [dbG4_armRest2_shape, dbG4_armRest3_shape, vcStmtListGen_cons_mk]
  unfold dbG4_plSub
  rw [vcStmtGen_expr_mk]
  refine dbH2_vc_subEq_lit2 (fld := "prev_length") (off := 184) (old := BitVec.ofNat 32 ml)
    hs_rM (fl_state_bl h (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb8 (hms8.2.2.1.trans (hms7.2.2.1.trans hrw)) (by rw [hms8.1, hms7.1]; exact hsz)
    (by rw [hms8.2.2.2.2, hms7.2.2.2.2]; exact hba) hpl8 (fun m9 hbm9 hrd9 => ?_)
  dsimp only
  rw [← dbG4_armRest3_shape]
  exact hL K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9

/-- `deflate_slow` with `prev_length -= 2` proved; the insert loop + rest of the prev-match arm narrowed. -/
noncomputable def dbH2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hPL2 : dbH2_PrevLoop2VCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbFin_deflateSlowSpec h userExt insInv insMeas hH hfw hLmEff hDist
    (dbH2_prevLoop_of h userExt _ _ _ _ hPL2) hMa hLv hI2 hA2

end Zlib.Proof
