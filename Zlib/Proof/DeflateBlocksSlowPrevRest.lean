import Zlib.Proof.DeflateBlocksSlowPrevArm

/-!
# `deflate_slow` "previous match was better" arm: `lookahead -= prev_length - 1; prev_length -= 2;`
(`Zlib.Proof.DeflateBlocksSlowPrevRest`)

Reduces `dbG4_PrevRestVCS` to `dbG4_PrevLoopVCS` (the insert loop, `match_available = 0`,
`match_length = 2`, `strstart++`, the flush).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dbG4_armRest3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match dbG4_armRest2 prog gEnv m0 os0 insInv insMeas with
  | _ :: t => t
  | [] => []

def dbG4_plSub : AnnStmt :=
  .expr (.assign .subEq ((CExpr.var "s").arrow "prev_length") (.lit 2))

theorem dbG4_armRest2_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbG4_armRest2 prog gEnv m0 os0 insInv insMeas = dbG4_plSub :: dbG4_armRest3 prog gEnv m0 os0 insInv insMeas := rfl

def dbG4_loopStmt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match dbG4_armRest3 prog gEnv m0 os0 insInv insMeas with
  | a :: _ => a
  | [] => .nop

def dbG4_armRest4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match dbG4_armRest3 prog gEnv m0 os0 insInv insMeas with
  | _ :: t => t
  | [] => []

theorem dbG4_armRest3_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbG4_armRest3 prog gEnv m0 os0 insInv insMeas =
      dbG4_loopStmt prog gEnv m0 os0 insInv insMeas :: dbG4_armRest4 prog gEnv m0 os0 insInv insMeas := rfl

/-- The `lookahead -= prev_length - 1` decrement (as computed in `uInt`). -/
def dbG4_w1 (ml : Nat) : BitVec 32 :=
  BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ml)) -
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))

def dbG4_w2 : BitVec 32 := BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2))

/-- Narrowed: `prev_length -= 2` (an `int` right-hand side), the insert loop, `match_available = 0`,
`match_length = 2`, `strstart++` and the flush, after `lookahead -= prev_length - 1`. -/
def dbG4_PrevLoopVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 : Mem)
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
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L)
      (SymState.mk (RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
        "bflush" (.int .i32 bfv) (.int .i32)) [] m8 os)
      (dbG4_armRest2 prog gEnv m0 os0 insInv insMeas)

theorem dbG4_prevRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hL : dbG4_PrevLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbG4_PrevRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI m7 bfv
    hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv
  have hok := internalStateLayoutOK_of_init h
  have hFa' := hFa
  obtain ⟨_, hs_r, _, _, _, r_pl, _, _, r_lk, _, h258, _, hlk32, _, _, _, _,
    ⟨sblk, hsb, _, hrw, hsz, hba⟩, _⟩ := hFa'
  obtain ⟨sblk7, hsb7, hms7, _⟩ := htbm.blk1Rel sblk hsb
  have hlidx : rlLIdx ml < 286 := by
    obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
    obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
    unfold rlLIdx; rw [← hbv_lc_eq]; omega
  have hfr7 : ∀ off, (off + 4 ≤ 212 ∨ 1360 ≤ off) → off + 4 ≤ 2504 → off < 2 ^ 63 →
      Sem.readVal prog.tags m7 stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
        Sem.readVal prog.tags m6 stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) := fun off h1 h2 h3' =>
    htbm.readVal1_nat_unchanged hsb h3' (fun j hj hP => by
      rw [← sizeofTy_unqual] at hj; dsimp only [CTy.unqual] at hj; rw [sizeofTy_int] at hj
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)
  have hlk6 : Sem.readVal prog.tags m6 stBid (Int64.ofNat 180) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    have := readVal_of_readField?_schema hok rfl (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) r_lk
    simpa using this
  have hpl6 : Sem.readVal prog.tags m6 stBid (Int64.ofNat 184) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 ml)) := by
    have := readVal_of_readField?_schema hok rfl (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) r_pl
    simpa using this
  have hlk7 := (hfr7 180 (by omega) (by omega) (by omega)).trans hlk6
  have hpl7 := (hfr7 184 (by omega) (by omega) (by omega)).trans hpl6
  let rM := RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
    "bflush" (.int .i32 bfv) (.int .i32)
  have hs_rM : rM.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ (SymState.mk rM [] m7 os) _
  rw [dbG4_armRest_shape, dbG4_armRest2_shape, vcStmtListGen_cons_mk]
  unfold dbG4_laSub
  rw [vcStmtGen_expr_mk]
  refine vc_stField_subEq_u32 (fld := "lookahead") (off := 180) (w := dbG4_w1 ml) (old := BitVec.ofNat 32 look)
    hs_rM (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb7 (hms7.2.2.1.trans hrw) (by rw [hms7.1]; exact hsz) (by rw [hms7.2.2.2.2]; exact hba) hlk7
    (fun Kr hKr => ?_) (fun m8 hbm8 hrd8 => ?_)
  · have hpl7f : readField? prog.tags m7 (.ptr stBid 0) "internal_state" "prev_length" =
        some (.int .u32 (BitVec.ofNat 32 ml)) := by
      have hn := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
        (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
        (by simpa [Sem.readVal, CTy.unqual] using hpl7) (by omega)
      exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hn).2
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hs_rM (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hpl7f ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    exact ⟨fun hc => absurd hc (by decide), hKr⟩
  · dsimp only
    rw [← dbG4_armRest2_shape]
    exact hL K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
      m7 m8 bfv hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8

/-- `deflate_slow` with the prev-match arm reduced to its entry facts and the insert loop + flush. -/
noncomputable def dbG4_deflateSlowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPF : dbG4_PrevFactsObl prog gEnv m0 os0)
    (hPL : dbG4_PrevLoopVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hM : dbG2_SlowElseMemOblW prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG4_deflateSlowSpec h userExt insInv insMeas hH hfw hLmEff hPF
    (dbG4_prevRest_of h userExt _ _ _ _ hPL) hMa hM hB hA2 hEI

end Zlib.Proof
