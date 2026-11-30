import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop5

/-!
# `deflate_slow` prev-match arm: composition with the proved insert loop (`Zlib.Proof.DeflateBlocksSlowPrevLoop5b`)

The insert loop needs `max_insert = strstart + lookahead - MIN_MATCH` (H2's chain quantified the
`max_insert` value arbitrarily), so G4's / H2's arm reductions are re-done here with the extra premise
`dbK2_MIok` (copies `dbK2_prevArm_of`, `dbK2_prevRest_of`, `dbK2_prevLoop_of`; the first one discharges
it from the declaration's VC). The loop VC (`dbK2_PrevLoop3VCS`, annotation `dbK2_insInv`) is proved from
`dbK2_loop_vc` plus the narrowed loop-entry facts `dbK2_LoopEntryObl` (hash state `dbD4_P` at `strstart`
and `dbK2_Static` at the loop-entry memory, transported from the slow loop invariant).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- The `max_insert` value: `strstart + lookahead - 3` in `uInt` arithmetic. -/
def dbK2_MIok (MI : BitVec 32) (ss look : Nat) : Prop := MI.toNat = (ss + look + (2 ^ 32 - 3)) % 2 ^ 32

theorem dbK2_vu (x : BitVec IntKind.u32.bits) : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 x) = x := by
  show BitVec.ofInt 32 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem dbK2_tn (x : BitVec IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 x)).toNat = x.toNat := by
  rw [dbK2_vu]

theorem dbK2_tn32 (n : Nat) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 n))).toNat = n % 4294967296 := by
  show (BitVec.ofInt 32 ((BitVec.ofNat 32 n).toNat : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem dbK2_c3 : (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3))).toNat = 3 :=
  rfl

theorem dbK2_mi_val (ss look : Nat) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32
        (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ss)) +
          BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 look)))) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3))))).toNat =
      (ss + look + (2 ^ 32 - 3)) % 2 ^ 32 := by
  have e32 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
  rw [dbK2_tn, BitVec.toNat_sub, dbK2_tn, BitVec.toNat_add, dbK2_tn32, dbK2_tn32, dbK2_c3, e32]
  omega

def dbK2_PrevRestVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 : Mem) (bfv : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    dbK2_MIok MI ss look →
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
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L)
      (SymState.mk (RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
        "bflush" (.int .i32 bfv) (.int .i32)) [] m7 os)
      (dbG4_armRest prog gEnv m0 os0 insInv insMeas)

def dbK2_PrevLoopVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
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
    dbK2_MIok MI ss look →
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

def dbK2_PrevLoop2VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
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
    dbK2_MIok MI ss look →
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

theorem dbK2_prevArm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hF : dbG4_PrevFactsObl prog gEnv m0 os0)
    (hR : dbK2_PrevRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost h3 hle
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨pbufBid, pm, sn, se, litBuf, oldL, oldD, hFa⟩ := hF K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv
    ml6 ma6 hctx hpost h3 hle
  have hFa' := hFa
  obtain ⟨hlib, hs_r, hdc, hlc, ⟨vbf, hbf⟩, r_pl, r_ss, r_pm, r_lk, _, h258, hss32, hlk32, hpm2, hd, hse32, hne,
    ⟨sblk, hsb, hk0, hrw, hsz, hba⟩, ⟨pblk, hpb, hpk, hprw, hpsz⟩, hlim, hsn32, hsymBuf, hsnrd, hserd,
    hrdL, hL, hrdD, hD⟩ := hFa'
  have hL' : r'.length = L := hctx.2.2.2.2.2.2.2.2.2.2.2.1
  rw [dbG4_arm_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold dbG4_maxInsDecl
  rw [vcDeclList_reg_expr_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_lk ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uInt" (CTy.int IntKind.u32))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uInt" (CTy.int IntKind.u32))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u32) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [dbG4_armRest_shape, vcStmtListGen_cons_mk]
  refine dbG4_slow_tally_vc h hlib
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r)
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hdc)
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hlc)
    r_pl h3 h258 r_ss r_pm hss32 hpm2 hd hne hsb hk0 hrw hsz hba hpb hpk hprw hpsz hlim hsn32 hsymBuf hsnrd
    hrdL hL hrdD hD (fun m7 pblk7 htbm hsn7 hL7 hD7 hp7 hb0 hb1 hb2 => ?_)
  have hsn7n := readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn7 (by omega)
  obtain ⟨_, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn7n
  have hse7 : Sem.readVal prog.tags m7 stBid (Int64.ofNat 5904) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 se)) := by
    have hlidx : rlLIdx ml < 286 := by
      obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
      obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
      unfold rlLIdx; rw [← hbv_lc_eq]; omega
    have hdc30 : fdDCode (dbM2_ud ss pm) < 30 := fdDCode_lt h hpm2.2 hd
    rw [htbm.readVal1_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hserd
  have hse7n := readNatField?_of_readVal_u32_bl hok fd_sym_end rfl hse7 hse32
  obtain ⟨_, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl hse7n
  refine dbG4_bflush_vc h
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r)
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf) hsn_rf hse_rf (by omega) hse32 (fun bfv hbfv => ?_)
  dsimp only
  have hex : ∀ (rM : RegEnv) (dv : BitVec 16) (lv : BitVec 8),
      SymState.exitBlock (SymState.mk (RegEnv.set (("dist", .int .u16 dv, CTy.typedef "ush" (CTy.int IntKind.u16)) ::
          ("len", .int .u8 lv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rM) "bflush" (.int .i32 bfv) (.int .i32))
        [] m7 os) rM.length 0 =
      SymState.mk (RegEnv.set rM "bflush" (.int .i32 bfv) (.int .i32)) [] m7 os := by
    intro rM dv lv
    simp [SymState.exitBlock, RegEnv.set_cons, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [hex]
  simp only [hL', List.length_nil]
  exact hR K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD _ m7
    bfv hctx hpost h3 hle hFa (dbK2_mi_val ss look) htbm hsn7 hL7 hD7
    (fun pblk' hp' => by rw [hp7, Option.some.injEq] at hp'; subst hp'; exact ⟨hb0, hb1, hb2⟩) hbfv

theorem dbK2_prevRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hL : dbK2_PrevLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbK2_PrevRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI m7 bfv
    hctx hpost h3 hle hFa hMI htbm hsn7 hL7 hD7 hby hbfv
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
      m7 m8 bfv hctx hpost h3 hle hFa hMI htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8

theorem dbK2_prevLoop_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hL : dbK2_PrevLoop2VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbK2_PrevLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI m7 m8 bfv
    hctx hpost h3 hle hFa hMI htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8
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
    m7 m8 m9 bfv hctx hpost h3 hle hFa hMI htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9

def dbK2_PrevLoop3VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (K' : ContPost),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    dbK2_MIok MI ss look →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    (∀ s1, dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 → K'.normal s1) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K'
      (SymState.mk (dbH2_rM MI r' bfv) [] m9 os)
      (dbG4_loopStmt prog gEnv m0 os0 (dbK2_insInv prog) (dbH2_insMeas prog.tags))

/-- Narrowed: the loop-entry facts at `m9` (frame transport from the slow loop invariant): the hash state at
bound `strstart + 1` and the static facts (window initialized below `strstart + lookahead`, …). -/
def dbK2_LoopEntryObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    dbK2_MIok MI ss look →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    ∃ (hb pb : BlockId) (hs ws : Nat) (hblk0 pblk0 : Block),
      dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 m9 ss ∧
      dbK2_Static prog.tags m9 stBid hb pb hs ws hblk0 pblk0 MI ∧ ss + ml + 1 < 65536 ∧
      dbH2_HashPin prog.tags m9 stBid hb pb hs ws hblk0 pblk0 ∧
      dbH2_InsPin prog.tags m9 stBid ss (ml - 2) MI.toNat ∧
      dbH2_HeadAt prog.tags m9 m9 stBid hb hs (ss + 1) (ss + (ml - 2) + 1)

theorem dbK2_w2_sub {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) :
    BitVec.ofNat 32 ml - dbH2_w2 = BitVec.ofNat 32 (ml - 2) := by
  have e : dbH2_w2 = BitVec.ofNat 32 2 := by decide
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem dbK2_prevLoop3_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hE : dbK2_LoopEntryObl prog gEnv m0 os0) :
    dbK2_PrevLoop3VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv K' hctx hpost h3 hle hFa hMI htbm hbm8 hrd8 hbm9 hrd9 hexit
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hb, pb, hs, ws, hblk0, pblk0, hP, hstat, hE16, hPin, hIns, hHd⟩ :=
    hE K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
      m7 m8 m9 hctx hpost h3 hle hFa hMI htbm hbm8 hrd8 hbm9
  have hFa' := hFa
  obtain ⟨_, hs_r, _, _, _, _, _, _, _, _, h258, hss32, _, _, _, _, _,
    ⟨sblk, hsb, _, _, _, _⟩, _⟩ := hFa'
  have hhh' : r'.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy) :=
    hctx.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hss6, _, _, _⟩ := hpost
  obtain ⟨sblk7, hsb7, _, _⟩ := htbm.blk1Rel sblk hsb
  obtain ⟨sblk8, hsb8, _, _⟩ := hbm8.blkRel sblk7 hsb7
  have hss9 : Sem.readVal prog.tags m9 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hbm9.readVal_nat_unchanged hsb8 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm8.readVal_nat_unchanged hsb7 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsb (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss6
  have hc0 := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss9 hss32
  rw [dbK2_w2_sub h3 h258] at hrd9
  have hj0 := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd9 (by omega)
  have hs_rM : (dbH2_rM MI r' bfv).lookup "s" = some (.ptr stBid 0, huffSPtrTy) := by
    unfold dbH2_rM
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hhh : (dbH2_rM MI r' bfv).lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy) := by
    unfold dbH2_rM
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hhh'
  have hmi : (dbH2_rM MI r' bfv).lookup "max_insert" =
      some (.int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) := by
    unfold dbH2_rM
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp
  rw [dbH3_loopStmt_shape]
  exact dbK2_loop_vc h hs_rM hmi ⟨_, hhh⟩ hc0 hj0 (by omega) (by omega) hP hstat hPin hIns hHd hexit

theorem dbK2_prevLoop2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hLoop : dbK2_PrevLoop3VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (hTail : dbH2_PrevTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    dbK2_PrevLoop2VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm (dbK2_insInv prog) (dbH2_insMeas prog.tags) := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv hctx hpost h3 hle hFa hMI htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) _
  rw [dbG4_armRest3_shape, dbH2_armRest4_shape, vcStmtListGen_cons_mk]
  exact hLoop K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv _ hctx hpost h3 hle hFa hMI htbm hbm8 hrd8 hbm9 hrd9
    (fun s1 hex => hTail K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf
      oldL oldD MI m7 m8 m9 bfv s1 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex)

/-- The match-available arm's obligation does not depend on the prev-arm loop annotation. -/
theorem dbK2_maArm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv insInv' : SymState → Nat → SymState → Prop} {insMeas insMeas' : SymState → Nat}
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv' insMeas' := hMa


/-- `deflate_slow` with the prev-match arm's insert loop proved (annotation `dbK2_insInv` / `dbH2_insMeas`);
remaining: the loop-entry facts `hEntry` and the arm's final flush / glue `hFl`. -/
noncomputable def dbK2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG7_deflateSlowSpec h userExt (dbK2_insInv prog) (dbH2_insMeas prog.tags) hH hfw hLmEff
    (dbK2_prevArm_of h userExt _ _ _ _ (dbG4_prevFacts_holds h hDist)
      (dbK2_prevRest_of h userExt _ _ _ _ (dbK2_prevLoop_of h userExt _ _ _ _
        (dbK2_prevLoop2_of userExt _ _ _ _ (dbK2_prevLoop3_holds h userExt _ _ _ _ hEntry)
          (dbH2_prevTail_of h userExt _ _ _ _ hFl)))))
    (dbK2_maArm_of userExt _ _ _ _ hMa) hLv hI2 hA2

/-- (A2) `deflate_slow` with `hH` (M11 at entry) and `hfw` (M11 through `fill_window`) discharged. -/
noncomputable def dbA2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbK2_deflateSlowSpec h userExt dbA2_slowEntryHead_holds dbA2_fillWindowM11_holds hLmEff hDist hEntry hFl
    hMa hLv hI2 hA2

end Zlib.Proof
