import Zlib.Proof.DeflateBlocksRleTallyDist3

/-!
# `deflate_rle` match arm: the `bflush` statement after `_tr_tally_dist`
(`Zlib.Proof.DeflateBlocksRleTallyDist4`)

Proves `RleDistBflushVC` from `RleDistEmitGlue`, which is only the re-establishment of
`HuffEmittedS` after `lookahead -= match_length; strstart += match_length; match_length = 0`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Narrowed: `HuffEmittedS` after the match arm's three field updates (emission glue only). -/
def RleDistEmitGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m ma m5 : Mem) (os : OSState) (n ml : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (litBuf sn se oldL oldD look ss : Nat) (bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    3 ≤ ml → ml ≤ 258 →
    stBid = dw.stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_end" = some se →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    ml ≤ look → 1 ≤ ss →
    Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL)) →
    Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) →
    TwoBlkMut ma m5 stBid dw.pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 ≤ i ∧ i < 2506))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m5 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk5, m5.blocks dw.pbufBid = some pblk5 →
      pblk5.bytes (litBuf + sn) = .byte (UInt8.ofNat 1) ∧ pblk5.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
      pblk5.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) →
    ∀ m3, BlkMut m5 m3 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - ml))) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + ml))) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
      HuffEmittedS rleScratch prog gEnv m0 os0 s0 n
        { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m3, os := os }

theorem rleDistBflushVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : RleDistEmitGlue prog gEnv m0 os0) :
    RleDistBflushVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 r m ma m5 os n ml stBid flush sb soff dw litBuf sn oldL oldD hl1 hl2 hr0 hs0 hmid hbm hrd h3 h258
    hrun hst hinv hlb hsn hrdLm hrdDm htbm hsn5 hrdL5 hrdD5 hbytes hN
  subst hst
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', _, hpre, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  obtain ⟨_, stB3, fl3, hargs3, hx⟩ := hpre
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨look, ss, hlk, hmlk, hss, hss1⟩ := hrun
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, sn0, se, _, _, _, _, _, _, _,
     _, _, _, _, _, _, hsn0_m, hse_m, _, _, _, _, _, _,
     _, hlb_hi, _, hse_eq, _⟩
  rw [hsn, Option.some.injEq] at hsn0_m; subst sn0
  obtain ⟨sblk0, hsb0, _, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  obtain ⟨sblkA, hsbA, hmsA, _⟩ := hbm.blkRel sblk0 hsb0
  obtain ⟨sblk5, hsb5, hms5, _⟩ := htbm.blk1Rel sblkA hsbA
  have hfr : ∀ off, (off + 4 ≤ 160 ∨ 164 ≤ off) → off + 4 ≤ 212 ∨ (1354 ≤ off ∧ off + 4 ≤ 2504) ∨ (2506 ≤ off ∧ off + 4 ≤ 5900) ∨ 5904 ≤ off →
      off < 2 ^ 63 →
      Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u32) := fun off h1 h2 h3' => by
    have hlidx : rlLIdx ml < 286 := by
      obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
      obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
      unfold rlLIdx; rw [← hbv_lc_eq]; omega
    rw [htbm.readVal1_nat_unchanged hsbA h3' (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm.readVal_nat_unchanged hsb0 h3' (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  -- `sym_end` / `sym_next` at `m5`
  obtain ⟨hse32, hse_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_end rfl hse_m
  have hse_rd : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 5904) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 se)) := by
    rw [hfr 5904 (by omega) (by omega) (by omega)]; simpa [Sem.readVal, CTy.unqual] using hse_rd_t
  have hse5 := readNatField?_of_readVal_u32_bl hok fd_sym_end rfl hse_rd hse32
  have hroom : sn + 3 ≤ se := hx.2.1 sn se hsn hse_m
  have hsn5n := readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn5 (by omega)
  obtain ⟨_, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl hse5
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn5n
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_r' : RegEnv.lookup rD "s" = some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hbf' : RegEnv.lookup rD "bflush" = some (vbf, .int .i32) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ { regs := rD, stack := [], mem := m5, os := os } _
  rw [vcStmtListGen_singleton_mk]; unfold rlBflushStmt
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hse_rf ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((sn + 3 : Nat) : Int) (se : Int) = true then 1 else 0)) = bfv
  have hbfv_prop : bfv.toInt ≠ 0 ↔ sn + 3 = se := by
    subst hbfv
    by_cases hq : sn + 3 = se
    · rw [cmpOrd_eq_true (by omega)]; simp only [↓reduceIte, hq, iff_true]; decide
    · rw [cmpOrd_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide
  have hex : SymState.exitBlock
      { regs := RegEnv.set rD "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os } := by
    simp [rD, SymState.exitBlock, RegEnv.set_cons, Nat.add_assoc, Nat.add_sub_cancel_left]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- reads for `RleDistTallied`
  obtain ⟨hlk32, hlk_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk
  obtain ⟨hss32, hss_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss
  have hlk5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 180) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    have := (hfr 180 (by omega) (by omega) (by omega)).trans (by simpa [Sem.readVal, CTy.unqual] using hlk_rd_t)
    simpa [Sem.readVal, CTy.unqual] using this
  have hss5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 172) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    have := (hfr 172 (by omega) (by omega) (by omega)).trans (by simpa [Sem.readVal, CTy.unqual] using hss_rd_t)
    simpa [Sem.readVal, CTy.unqual] using this
  have hml5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml)) := by
    rw [htbm.readVal1_nat_unchanged hsbA (by omega) (fun j hj hP => by
      have hlidx : rlLIdx ml < 286 := by
        obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
        obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
        unfold rlLIdx; rw [← hbv_lc_eq]; omega
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd
  have hssml : ss + ml < 2 ^ 32 := by
    obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ss := Option.some.inj (q5'.symm.trans hss)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  refine hN _ ⟨rfl, by simp, hs_rB, look, ss, ml, sblk5, hlk5, hss5, hml5, hmlk, hlk32, by omega, hssml, hsb5,
    hms5.2.2.1.trans (hmsA.2.2.1.trans hrw0), by rw [hms5.1, hmsA.1]; exact hsz0,
    by rw [hms5.2.2.2.2, hmsA.2.2.2.2]; exact hba0, fun m3 hbm3 r1 r2 r3 => ?_⟩
  exact hG s0 r m ma m5 os n ml dw.stBid flush sb soff dw litBuf sn se oldL oldD look ss bfv hl1 hl2 hr0 hs0 hmid
    hbm hrd h3 h258 rfl hinv hlb hsn hse_m hlk hss hmlk hss1 hrdLm hrdDm htbm hsn5 hrdL5 hrdD5 hbytes hbfv_prop
    m3 hbm3 r1 r2 r3

/-- `deflate_rle` with the finished callees; only the match-arm emission glue remains. -/
noncomputable def deflateRleSpec_closedAll10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hG : RleDistEmitGlue prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateRleSpec_closedAll9 h userExt hHdrSmall (rleDistBflushVC_of h userExt _ _ _ _ hG)

end Zlib.Proof
