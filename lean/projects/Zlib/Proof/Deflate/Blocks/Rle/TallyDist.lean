import Zlib.Proof.Deflate.Blocks.Rle.MatchTail

/-!
# `deflate_rle`: the inline `_tr_tally_dist(s, 1, match_length - MIN_MATCH, bflush)` block
(`Zlib.Proof.DeflateBlocksRleTallyDist`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def rlSymPush (rhs : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next"))) rhs)

def rlLtreeInc : AnnStmt :=
  .expr (.incDec .postInc (.member (.member (.index (.arrow (.var "s") "dyn_ltree")
    (.binary .add (.binary .add (.index (.var "_length_code") (.var "len")) (.lit 256)) (.lit 1))) "fc") "freq"))

def rlDtreeInc : AnnStmt :=
  .expr (.incDec .postInc (.member (.member (.index (.arrow (.var "s") "dyn_dtree")
    (.paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256))
      (.index (.var "_dist_code") (.var "dist"))
      (.index (.var "_dist_code") (.binary .add (.lit 256) (.paren (.binary .shr (.paren (.var "dist")) (.lit 7))))))))
    "fc") "freq"))

def rlBflushStmt : AnnStmt :=
  .expr (.assign .eq (.var "bflush") (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))

def rlLenInit : CExpr :=
  .cast (.typedef "uch" (.int .u8)) (.paren (.paren (.binary .sub ((CExpr.var "s").arrow "match_length") (.lit 3))))

def rlDistInit : CExpr := .cast (.typedef "ush" (.int .u16)) (.paren (.lit 1))

def rlLenDecl : VarDecl := { name := "len", ty := .typedef "uch" (.int .u8), init? := some (.expr rlLenInit) }

def rlDistDecl : VarDecl := { name := "dist", ty := .typedef "ush" (.int .u16), init? := some (.expr rlDistInit) }

theorem rleTallyDistBlk_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    rleTallyDistBlkS prog gEnv m0 os0 =
      .block [.decl rlLenDecl, .decl rlDistDecl,
        rlSymPush (.cast (.typedef "uch" (.int .u8)) (.var "dist")),
        rlSymPush (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8)))),
        rlSymPush (.var "len"),
        .expr (.incDec .postDec (.var "dist")),
        rlLtreeInc, rlDtreeInc, rlBflushStmt] := rfl

theorem rl_lenv {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) :
    BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 (BitVec.ofInt IntKind.u8.bits
      (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ml)) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)))))) =
      BitVec.ofNat 8 (ml - 3) := by
  have e1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3) = 3 := by decide
  have e2 : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ml) = (ml : Int) := by
    show ((BitVec.ofNat 32 ml).toNat : Int) = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  erw [bv32_ofInt_sub_rl]
  rw [show (ml : Int) - 3 = ((ml - 3 : Nat) : Int) by omega]
  have e3 : valIntNum IntKind.u32 (BitVec.ofInt 32 ((ml - 3 : Nat) : Int)) = ((ml - 3 : Nat) : Int) := by
    show ((BitVec.ofInt 32 ((ml - 3 : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e3]
  have e4 : valIntNum IntKind.u8 (BitVec.ofInt IntKind.u8.bits ((ml - 3 : Nat) : Int)) = ((ml - 3 : Nat) : Int) := by
    show ((BitVec.ofInt 8 ((ml - 3 : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e4]; exact BitVec.ofInt_natCast _ _

theorem rl_dist1 : BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u16
    (BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) = BitVec.ofNat 16 1 := rfl

theorem rl_rhs2 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {rD : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mh : List (BlockId × Int64 × Nat)}
    (hd_l : RegEnv.lookup rD "dist" = some (.int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16))) :
    vcExprR prog cfg contracts gEnv { regs := rD, stack := stk, mem := m, os := os } [] mh
      (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8))))
      fun rv _ s3 mv3 mh3 =>
        s3 = { regs := rD, stack := stk, mem := m, os := os } ∧ mv3 = [] ∧ mh3 = mh ∧ rv = .int .u8 (BitVec.ofNat 8 0) := by
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcR_var_gen_bl hd_l rfl List.not_mem_nil Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u16.promote = .i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨by first | decide | exact ⟨by decide, by decide⟩, ?_⟩
  exact vcCast_int_pure (k2 := .u8) rfl (by refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl)

theorem rle_tally_dist_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {mo m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {sn se ml : Nat}
    (hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy))
    (hinv : DeflateStateInv prog.tags gEnv mo (.ptr sb soff) dw)
    (hbm : BlkMut mo m dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4))
    (hml : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)))
    (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (hsn : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hse : readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hroom : sn + 3 ≤ se)
    (hrest : ∀ (m3 : Mem) (litBuf : Nat) (pblk3 : Machine.Block),
      readNatField? prog.tags mo (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
      TwoBlkMut m m3 dw.stBid dw.pbufBid (fun i => 5900 ≤ i ∧ i < 5904)
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m3 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      m3.blocks dw.pbufBid = some pblk3 →
      pblk3.bytes (litBuf + sn) = .byte (UInt8.ofNat 1) → pblk3.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) →
      pblk3.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m3, os := os }
        [.expr (.incDec .postDec (.var "dist")), rlLtreeInc, rlDtreeInc, rlBflushStmt]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (rleTallyDistBlkS prog gEnv m0 os0) := by
  have hok := internalStateLayoutOK_of_init h
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hml (by omega)
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  rw [rleTallyDistBlk_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold rlLenDecl rlLenInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hml_rf ?_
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
  rw [rl_lenv h3 h258]
  -- `ush dist = (ush)(1)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold rlDistDecl rlDistInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_lit_mk]
  have hsz2 : max 1 (sizeofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal2 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u16) rfl ?_
  refine vcCast_int_pure (k2 := .u16) rfl ⟨hsz2, hal2, rfl, ⟨_, rfl⟩, fun v1 hv1 => ?_⟩
  subst hv1
  rw [vcDeclList_nil_mk, contPost_normal_mk, rl_dist1]
  dsimp only
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  obtain ⟨sblk0, hsb0, _, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, hma0_m, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  rw [hsn, Option.some.injEq] at hsn0_m; subst sn0; rw [hse, Option.some.injEq] at hse0_m; subst se0
  have hsymBuf_rd0 : Sem.readVal prog.tags mo dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  obtain ⟨_, hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl hsn
  have hsn_rdo : Sem.readVal prog.tags mo dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  obtain ⟨sblkM, hsbM, hmsM, _⟩ := hbm.blkRel sblk0 hsb0
  have hsymBuf_rdM : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [hbm.readVal_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    rw [hbm.readVal_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]; exact hsn_rdo
  have hpM : m.blocks dw.pbufBid = some pblk0 := (hbm.otherEq _ (Ne.symm hne)).trans hp0
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_r' : RegEnv.lookup rD "s" = some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hd_l : RegEnv.lookup rD "dist" = some (.int .u16 (BitVec.ofNat 16 1), CTy.typedef "ush" (CTy.int IntKind.u16)) := by
    simp only [rD, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  have hl_l : RegEnv.lookup rD "len" = some (.int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy _ { regs := rD, stack := [], mem := m, os := os } _
  -- push 1: `(uch)dist`
  rw [vcStmtListGen_cons_mk]; unfold rlSymPush; rw [vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 1) (k := .u8) (w := BitVec.ofNat 8 1) rfl h.prog_tags_eq hne
    hs_r' hsbM (hmsM.2.2.1.trans hrw0) (hmsM.1.symm ▸ hsz0) (hmsM.2.2.2.2.symm ▸ hba0) hpM hprw0 (by omega) (by omega)
    (by omega) hsymBuf_rdM hsn_rd0
    (fun _ => by
      rw [vcExprR_cast_mk]
      exact vcR_var_gen_bl hd_l rfl List.not_mem_nil Val.noConfusion (vcCast_int_pure (k2 := .u8) rfl ⟨rfl, rfl, rfl, rfl⟩))
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblkM hsbM
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk0 hpM; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsbM (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rdM
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 0) (k := .u8) (w := BitVec.ofNat 8 0) rfl h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans (hmsM.2.2.1.trans hrw0)) (hms1.1.symm ▸ hmsM.1.symm ▸ hsz0)
    (hms1.2.2.2.2.symm ▸ hmsM.2.2.2.2.symm ▸ hba0)
    hp1 (hmp1.2.2.1.trans hprw0) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => rl_rhs2 hd_l)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblkM hsbM
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk0 hpM; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsbM (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rdM
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 (ml - 3)) (k := .u8) (w := BitVec.ofNat 8 (ml - 3))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 (ml - 3)) = ((BitVec.ofNat 8 (ml - 3)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans (hmsM.2.2.1.trans hrw0)) (hms2.1.symm ▸ hmsM.1.symm ▸ hsz0)
    (hms2.2.2.2.2.symm ▸ hmsM.2.2.2.2.symm ▸ hba0)
    hp2 (hmp2.2.2.1.trans hprw0) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hl_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only
  have htbm03 := htbm02.trans htbm23
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  refine hrest m3 litBuf pblk3 hlb_m (htbm03.mono ?_ ?_) hsn_rd3 hp3 ?_ ?_ ?_
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rw [hbp23 _ (by omega), hbp12 _ (by omega)]; simpa using hb0_1
  · rw [show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega)]; simpa using hb1_2
  · rw [show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega]
    have e : (BitVec.ofNat 8 (ml - 3)).toNat = ml - 3 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [← e]; simpa using hb2_3

end Zlib.Proof
