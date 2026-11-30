import Zlib.Proof.Deflate.Blocks.Slow.LmPP
import Zlib.Proof.Deflate.Blocks.Fast.TallyDist

/-!
# `deflate_slow`, "previous match was better" arm: the inline `_tr_tally_dist(s, strstart - 1 - prev_match,
prev_length - MIN_MATCH, bflush)` (`Zlib.Proof.DeflateBlocksSlowPrevTally`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dbG4_lenInit : CExpr :=
  .cast (.typedef "uch" (.int .u8)) (.paren (.paren (.binary .sub ((CExpr.var "s").arrow "prev_length") (.lit 3))))

def dbG4_lenDecl : VarDecl := { name := "len", ty := .typedef "uch" (.int .u8), init? := some (.expr dbG4_lenInit) }

def dbG4_distInit : CExpr :=
  .cast (.typedef "ush" (.int .u16)) (.paren (.paren (.binary .sub
    (.binary .sub ((CExpr.var "s").arrow "strstart") (.lit 1)) ((CExpr.var "s").arrow "prev_match"))))

def dbG4_distDecl : VarDecl := { name := "dist", ty := .typedef "ush" (.int .u16), init? := some (.expr dbG4_distInit) }

def dbG4_tallyBlk : AnnStmt :=
  .block [.decl dbG4_lenDecl, .decl dbG4_distDecl,
    rlSymPush (.cast (.typedef "uch" (.int .u8)) (.var "dist")),
    rlSymPush (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8)))),
    rlSymPush (.var "len"),
    .expr (.incDec .postDec (.var "dist")),
    rlLtreeInc, rlDtreeInc, rlBflushStmt]

theorem dbG4_tallyBlk_shape : dbG4_tallyBlk =
    .block [.decl dbG4_lenDecl, .decl dbG4_distDecl,
      rlSymPush (.cast (.typedef "uch" (.int .u8)) (.var "dist")),
      rlSymPush (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8)))),
      rlSymPush (.var "len"),
      .expr (.incDec .postDec (.var "dist")),
      rlLtreeInc, rlDtreeInc, rlBflushStmt] := rfl

def dbG4_maxInsDecl : VarDecl :=
  { name := "max_insert", ty := .typedef "uInt" (.int .u32),
    init? := some (.expr (.binary .sub (.binary .add ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "lookahead"))
      (.lit 3))) }

def dbG4_armRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match slowArmPrevT prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: t) => t
  | _ => []

theorem dbG4_arm_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowArmPrevT prog gEnv m0 os0 insInv insMeas =
      .block (.decl dbG4_maxInsDecl :: .nop :: dbG4_tallyBlk :: dbG4_armRest prog gEnv m0 os0 insInv insMeas) := rfl

def dbG4_armRest2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match dbG4_armRest prog gEnv m0 os0 insInv insMeas with
  | _ :: t => t
  | [] => []

def dbG4_laSub : AnnStmt :=
  .expr (.assign .subEq ((CExpr.var "s").arrow "lookahead") (.binary .sub ((CExpr.var "s").arrow "prev_length") (.lit 1)))

theorem dbG4_armRest_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbG4_armRest prog gEnv m0 os0 insInv insMeas = dbG4_laSub :: dbG4_armRest2 prog gEnv m0 os0 insInv insMeas := rfl

theorem dbG4_dist_val {ss ms : Nat} (hss : ss < 2 ^ 32) (hms : ms + 1 ≤ ss) (hd : ss - 1 - ms < 65536) :
    BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u16 (BitVec.ofInt IntKind.u16.bits
      (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32
        (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ss)) -
          BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ms)))))) =
      BitVec.ofNat 16 (ss - 1 - ms) := by
  have e1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 := by decide
  rw [e1]
  erw [fd_val32 hss]
  have hin : BitVec.ofInt IntKind.u32.bits (ss : Int) - BitVec.ofInt IntKind.u32.bits 1 =
      BitVec.ofNat IntKind.u32.bits (ss - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.ofInt IntKind.u32.bits 1).toNat = 1 from rfl]
    simp only [IntKind.bits]; omega
  rw [hin]
  exact fd_dist_val (ss := ss - 1) (ms := ms) (by omega) (by omega) hd

/-- The `uInt` pending-match distance `(unsigned)(strstart - 1 - prev_match)`, exactly as the C computes it
(after a window slide `match_start` may have wrapped, so the plain-`Nat` difference is not the C value). -/
def dbM2_ud (ss pm : Nat) : Nat := (BitVec.ofNat 32 ss - 1#32 - BitVec.ofNat 32 pm).toNat

theorem dbM2_dist_val (ss ms : Nat) :
    BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u16 (BitVec.ofInt IntKind.u16.bits
      (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32
        (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ss)) -
          BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ms)))))) =
      BitVec.ofNat 16 (dbM2_ud ss ms) := by
  have e1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 := by decide
  rw [e1]
  have hu : ∀ k : IntKind, k.signed = false → ∀ v : BitVec k.bits, valIntNum k v = (v.toNat : Int) := by
    intro k hk v; simp only [valIntNum, hk, Bool.false_eq_true, ↓reduceIte]
  simp only [hu .u32 rfl, hu .u16 rfl, bitVec_ofInt_toNat]
  rw [show BitVec.ofInt IntKind.u32.bits (1 : Int) = 1#32 from rfl, BitVec.ofInt_natCast]
  rfl

theorem dbG4_slow_tally_head_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Machine.Block}
    {ml ss ms sn litBuf : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ml : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" =
      some (.int .u32 (BitVec.ofNat 32 ml))) (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ms : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_match" =
      some (.int .u32 (BitVec.ofNat 32 ms)))
    (_hss32 : ss < 2 ^ 32) (hms1 : ms < 2 ^ 32 ∧ 1 ≤ dbM2_ud ss ms) (hd : dbM2_ud ss ms ≤ 32768)
    (hne : stBid ≠ pbufBid)
    (hsb : m.blocks stBid = some sblk) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pbufBid = some pblk) (hprw : pblk.perm = .rw) (hpsz : litBuf + sn + 3 ≤ pblk.size)
    (hlim : litBuf + sn + 3 < 2 ^ 63) (hsn32 : sn + 3 < 2 ^ 32)
    (hsymBuf : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn : Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrest : ∀ (m3 : Mem) (pblk3 : Machine.Block),
      TwoBlkMut m m3 stBid pbufBid (fun i => 5900 ≤ i ∧ i < 5904)
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m3 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      m3.blocks pbufBid = some pblk3 →
      pblk3.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss ms) % 256)) →
      pblk3.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss ms) / 256)) →
      pblk3.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 (dbM2_ud ss ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m3, os := os }
        [.expr (.incDec .postDec (.var "dist")), rlLtreeInc, rlDtreeInc, rlBflushStmt]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } dbG4_tallyBlk := by
  have hok := internalStateLayoutOK_of_init h
  rw [dbG4_tallyBlk_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold dbG4_lenDecl dbG4_lenInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ml ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u8) rfl ?_
  refine vcCast_int_pure (k2 := .u8) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  erw [rl_lenv h3 h258]
  -- `ush dist = (ush)(strstart - match_start)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold dbG4_distDecl dbG4_distInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ms ?_
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hsz2 : max 1 (sizeofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal2 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u16) rfl ?_
  refine vcCast_int_pure (k2 := .u16) rfl ⟨hsz2, hal2, rfl, ⟨_, rfl⟩, fun v1 hv1 => ?_⟩
  subst hv1
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  erw [dbM2_dist_val ss ms]
  try dsimp only
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 (dbM2_ud ss ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_r' : RegEnv.lookup rD "s" = some (.ptr stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hd_l : RegEnv.lookup rD "dist" =
      some (.int .u16 (BitVec.ofNat 16 (dbM2_ud ss ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) := by
    simp only [rD, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  have hl_l : RegEnv.lookup rD "len" = some (.int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy _ { regs := rD, stack := [], mem := m, os := os } _
  -- push 1: `(uch)dist`
  rw [vcStmtListGen_cons_mk]; unfold rlSymPush; rw [vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 ((dbM2_ud ss ms) % 256)) (k := .u8)
    (w := BitVec.ofNat 8 ((dbM2_ud ss ms) % 256))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 ((dbM2_ud ss ms) % 256)) =
        ((BitVec.ofNat 8 ((dbM2_ud ss ms) % 256)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne
    hs_r' hsb hrw hsz hba hpb hprw (by omega) (by omega) (by omega) hsymBuf hsn
    (fun _ => fd_rhs1 (by omega) hd_l)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk hsb
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk hpb; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 ((dbM2_ud ss ms) / 256)) (k := .u8)
    (w := BitVec.ofNat 8 ((dbM2_ud ss ms) / 256))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 ((dbM2_ud ss ms) / 256)) =
        ((BitVec.ofNat 8 ((dbM2_ud ss ms) / 256)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans hrw) (hms1.1.symm ▸ hsz) (hms1.2.2.2.2.symm ▸ hba)
    hp1 (hmp1.2.2.1.trans hprw) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => fd_rhs2 (by omega) hd_l)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk hsb
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk hpb; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 (ml - 3)) (k := .u8) (w := BitVec.ofNat 8 (ml - 3))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 (ml - 3)) = ((BitVec.ofNat 8 (ml - 3)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans hrw) (hms2.1.symm ▸ hsz) (hms2.2.2.2.2.symm ▸ hba)
    hp2 (hmp2.2.2.1.trans hprw) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hl_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only
  have htbm03 := htbm02.trans htbm23
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  have e0 : (BitVec.ofNat 8 ((dbM2_ud ss ms) % 256)).toNat = (dbM2_ud ss ms) % 256 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e1 : (BitVec.ofNat 8 ((dbM2_ud ss ms) / 256)).toNat = (dbM2_ud ss ms) / 256 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 8 (ml - 3)).toNat = ml - 3 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine hrest m3 pblk3 (htbm03.mono ?_ ?_) hsn_rd3 hp3 ?_ ?_ ?_
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rw [hbp23 _ (by omega), hbp12 _ (by omega), ← e0]; exact hb0_1
  · rw [show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega), ← e1]; exact hb1_2
  · rw [show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega, ← e2]; exact hb2_3


/-- The whole slow `_tr_tally_dist` block (except the final `bflush` statement, left in `hres`). -/
theorem dbG4_slow_tally_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Machine.Block}
    {ml ss ms sn litBuf oldL oldD : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hdc_none : r.lookup "_dist_code" = none) (hlc_none : r.lookup "_length_code" = none)
    (r_ml : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" =
      some (.int .u32 (BitVec.ofNat 32 ml))) (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ms : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_match" =
      some (.int .u32 (BitVec.ofNat 32 ms)))
    (hss32 : ss < 2 ^ 32) (hms1 : ms < 2 ^ 32 ∧ 1 ≤ dbM2_ud ss ms) (hd : dbM2_ud ss ms ≤ 32768)
    (hne : stBid ≠ pbufBid)
    (hsb : m.blocks stBid = some sblk) (hk0 : sblk.kind = .heap) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pbufBid = some pblk) (hpk : pblk.kind = .heap) (hprw : pblk.perm = .rw)
    (hpsz : litBuf + sn + 3 ≤ pblk.size) (hlim : litBuf + sn + 3 < 2 ^ 63) (hsn32 : sn + 3 < 2 ^ 32)
    (hsymBuf : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn : Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrdL : Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL))) (hL : oldL + 1 < 65536)
    (hrdD : Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss ms) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD))) (hD : oldD + 1 < 65536)
    (hres : ∀ (m5 : Mem) (pblk5 : Machine.Block),
      TwoBlkMut m m5 stBid pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
          (2504 + 4 * fdDCode (dbM2_ud ss ms) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss ms) + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m5 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss ms) + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
      m5.blocks pbufBid = some pblk5 →
      pblk5.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss ms) % 256)) →
      pblk5.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss ms) / 256)) →
      pblk5.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 (dbM2_ud ss ms - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m5, os := os } [rlBflushStmt]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } dbG4_tallyBlk := by
  have hdc_lt : fdDCode (dbM2_ud ss ms) < 30 := fdDCode_lt h hms1.2 hd
  obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  have hlidx_lt : rlLIdx ml < 286 := by unfold rlLIdx; rw [← hbv_lc_eq]; omega
  refine dbG4_slow_tally_head_vc h hs_r r_ml h3 h258 r_ss r_ms hss32 hms1 hd hne hsb hrw hsz hba hpb hprw
    (by omega) (by omega) hsn32 hsymBuf hsn (fun m3 pblk3 htbm hsn3 hp3 hb0 hb1 hb2 => ?_)
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm.blk1Rel sblk hsb
  have hlib3 := htbm.libGlobalsOk hsb hk0 hpb hpk hlib
  have hrd3 : ∀ off, off + 2 ≤ 5900 → Sem.readVal prog.tags m3 stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat off) (.int .u16) := fun off h1 =>
    htbm.readVal1_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)
  refine fast_tally_dist_tail_vc h hlib3 hs_r hdc_none hlc_none hsb3 (hms3.2.2.2.1.trans hk0)
    (hms3.2.2.1.trans hrw) (by rw [hms3.1]; exact hsz) (by rw [hms3.2.2.2.2]; exact hba) h3 h258
    hms1.2 hd ((hrd3 _ (by omega)).trans hrdL) hL ((hrd3 _ (by omega)).trans hrdD) hD
    (fun m5 hbm35 hrdL5 hrdD5 => ?_)
  have hp5 : m5.blocks pbufBid = some pblk3 := (hbm35.otherEq _ (Ne.symm hne)).trans hp3
  refine hres m5 pblk3 ((htbm.trans (TwoBlkMut.of_blkMut1 hne hbm35)).mono
      (fun i hi => by rcases hi with hi | hi | hi <;> omega)
      (fun i hi => by rcases hi with hi | hi; exact hi; exact hi.elim)) ?_ hrdL5 hrdD5 hp5 hb0 hb1 hb2
  rw [hbm35.readVal_unchanged hsb3 (fun j hj => by
    rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
    dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  exact hsn3


end Zlib.Proof
