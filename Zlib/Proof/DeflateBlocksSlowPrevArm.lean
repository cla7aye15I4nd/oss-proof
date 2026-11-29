import Zlib.Proof.DeflateBlocksSlowPrevTally

/-!
# `deflate_slow`, "previous match was better" arm: `max_insert`, the tally and `bflush`
(`Zlib.Proof.DeflateBlocksSlowPrevArm`)

Proves `dbP6_SlowPrevArmVCS` from two narrowed obligations: `dbG4_PrevFactsObl` (explicit facts at the
arm's entry memory, frame transport) and `dbG4_PrevRestVCS` (`lookahead -= prev_length - 1;
prev_length -= 2;` the insert loop, `match_available = 0; match_length = 2; strstart++`, the flush).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Explicit facts at the arm's entry memory (`m`, registers `r`). -/
def dbG4_PrevFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (r : RegEnv) (m : Mem) (os : OSState)
    (stBid pbufBid : BlockId) (ss look ml pm sn se litBuf oldL oldD : Nat) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
  r.lookup "_dist_code" = none ∧ r.lookup "_length_code" = none ∧
  (∃ vbf, r.lookup "bflush" = some (vbf, .int .i32)) ∧
  readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
  readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
  readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_match" = some (.int .u32 (BitVec.ofNat 32 pm)) ∧
  readField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) ∧
  3 ≤ ml ∧ ml ≤ 258 ∧ ss < 2 ^ 32 ∧ look < 2 ^ 32 ∧ (pm < 2 ^ 32 ∧ 1 ≤ dbM2_ud ss pm) ∧ dbM2_ud ss pm ≤ 32768 ∧ se < 2 ^ 32 ∧
  stBid ≠ pbufBid ∧
  (∃ sblk, m.blocks stBid = some sblk ∧ sblk.kind = .heap ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
    sblk.baseAddr.toNat % 8 = 0) ∧
  (∃ pblk, m.blocks pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧ litBuf + sn + 3 ≤ pblk.size) ∧
  litBuf + sn + 3 < 2 ^ 63 ∧ sn + 3 < 2 ^ 32 ∧
  Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
    some (.ptr pbufBid (Int64.ofNat litBuf)) ∧
  Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) ∧
  Sem.readVal prog.tags m stBid 5904 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 se)) ∧
  Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 oldL)) ∧ oldL + 1 < 65536 ∧
  Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm) + 0)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 oldD)) ∧ oldD + 1 < 65536

/-- Narrowed: the arm's entry facts, from the arms context and the post-`longest_match` state. -/
def dbG4_PrevFactsObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    ∃ pbufBid pm sn se litBuf oldL oldD,
      dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD

/-- The arm block's exit continuation. -/
def dbG4_KB (K : ContPost) (L : Nat) : ContPost :=
  { normal := fun s' => (dbP6_KB K L).normal (s'.exitBlock L 0),
    onBreak := fun s' => (dbP6_KB K L).onBreak (s'.exitBlock L 0),
    onContinue := fun s' => (dbP6_KB K L).onContinue (s'.exitBlock L 0), onReturn := (dbP6_KB K L).onReturn,
    onGoto := fun lbl s' => (dbP6_KB K L).onGoto lbl (s'.exitBlock L 0) }

/-- Narrowed: the rest of the arm after the tally (and its `bflush` write), from explicit facts. -/
def dbG4_PrevRestVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 : Mem) (bfv : BitVec IntKind.i32.bits),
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
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L)
      (SymState.mk (RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
        "bflush" (.int .i32 bfv) (.int .i32)) [] m7 os)
      (dbG4_armRest prog gEnv m0 os0 insInv insMeas)

theorem dbG4_bflush_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {Kx : ContPost}
    {r : RegEnv} {mm : Mem} {os : OSState} {stBid : BlockId} {vbf : Val} {sn se : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hbf : r.lookup "bflush" = some (vbf, .int .i32))
    (hsn_rf : readField? prog.tags mm (.ptr stBid 0) "internal_state" "sym_next" = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hse_rf : readField? prog.tags mm (.ptr stBid 0) "internal_state" "sym_end" = some (.int .u32 (BitVec.ofNat 32 se)))
    (hsn32 : sn < 2 ^ 32) (hse32 : se < 2 ^ 32)
    (hk : ∀ bfv : BitVec IntKind.i32.bits, (bfv.toInt ≠ 0 ↔ sn = se) →
      Kx.normal { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := mm, os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kx
      { regs := r, stack := [], mem := mm, os := os } [rlBflushStmt] := by
  have hok := internalStateLayoutOK_of_init h
  rw [vcStmtListGen_singleton_mk]; unfold rlBflushStmt
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf,
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hse_rf ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  try rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf, vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf, vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  refine hk _ ?_
  have e : ∀ a : Nat, a < 2 ^ 32 → valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (a : Int)) = (a : Int) := by
    intro a ha
    show ((BitVec.ofInt 32 (a : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  erw [fd_val32 hsn32, fd_val32 hse32]
  by_cases hq : sn = se
  · rw [cmpOrd_eq_true (by rw [hq])]; simp only [↓reduceIte, hq, iff_true]; decide
  · rw [cmpOrd_eq_false (by rw [e sn hsn32, e se hse32]; exact_mod_cast hq)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide

theorem dbG4_prevArm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hF : dbG4_PrevFactsObl prog gEnv m0 os0)
    (hR : dbG4_PrevRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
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
    bfv hctx hpost h3 hle hFa htbm hsn7 hL7 hD7
    (fun pblk' hp' => by rw [hp7, Option.some.injEq] at hp'; subst hp'; exact ⟨hb0, hb1, hb2⟩) hbfv

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_slow` against the frozen types with the "previous match was better" arm reduced to its
entry facts (`hPF`) and the post-tally rest (`hPR`). -/
noncomputable def dbG4_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPF : dbG4_PrevFactsObl prog gEnv m0 os0)
    (hPR : dbG4_PrevRestVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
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
  dbG2_deflateSlowSpec2 h userExt insInv insMeas hH hfw hLmEff
    (dbG4_prevArm_of h userExt _ _ _ _ hPF hPR) hMa hM hB hA2 hEI

end Zlib.Proof
