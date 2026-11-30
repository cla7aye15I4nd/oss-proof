import Zlib.Proof.Deflate.Blocks.Slow.LmFacts
import Zlib.Proof.Deflate.Blocks.Slow.Pending
import Zlib.Proof.Deflate.Blocks.Slow.Else
import Zlib.Proof.Deflate.Blocks.Slow.ElseMem
import Zlib.Proof.Deflate.Blocks.Slow.S2L

/-!
# `deflate_slow`: the pending-literal (`match_available`) arm narrowed (`Zlib.Proof.DeflateBlocksSlowQ1Ma`)

`dbP6_SlowMaArmVCS` (hMa) from two obligations:
* `dbQ1_MaFactsObl` (the facts at the arm entry `m6` used by `_tr_tally_lit`): proved,
  `dbQ1_maFacts_holds`. The tally is verified by `dbQ1_tally_vc`, a copy of `slow_tally_vc` over explicit
  facts, since `DeflateStateInv` does not hold at `m6` (the head bucket written by this iteration's
  `INSERT_STRING` holds `strstart`, violating the strict head clause until `strstart++`).
* `dbQ1_MaContObl` (open): after the tally, the two `bflush` branches. The flush branch is
  `FLUSH_BLOCK_ONLY(s, 0)` before `strstart++`; its `_tr_flush_block` precondition (`TrFlushBlockPre`,
  which requires `DeflateStateInv`) is not satisfiable there for the same reason (correction C9, pending a
  relaxed-state contract). Both branches end in `dbQ1_MaIncObl` / `dbQ1_MaExit` (`strstart++;
  lookahead--; if (avail_out == 0) return need_more;`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxHeartbeats 4000000

theorem dbQ1_tally_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {dw : DeflateWitness}
    {sn se ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy))
    (hne : dw.stBid ≠ dw.pbufBid)
    {sblk0 : Machine.Block} (hsb0 : m.blocks dw.stBid = some sblk0) (hrw0 : sblk0.perm = .rw)
    (hsz0 : 5968 ≤ sblk0.size) (hba0 : sblk0.baseAddr.toNat % 8 = 0)
    (r_win : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0))
    {wblk : Machine.Block} {hw : Nat} (hwb : m.blocks dw.winBid = some wblk) (hwsz : hw ≤ wblk.size)
    (hwbytes : ∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u)
    {litBuf : Nat} {pblk0 : Machine.Block}
    (hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf)
    (hsymBuf_f : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_buf" =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)))
    (hlb_lo : 128 ≤ litBuf) (hlb_hi : litBuf ≤ 32768) (hse_eq : se = (litBuf - 1) * 3)
    (hp0 : m.blocks dw.pbufBid = some pblk0) (hprw0 : pblk0.perm = .rw) (hpsz0 : 4 * litBuf ≤ pblk0.size)
    (hsym_inv : DeflateSymTreeInv prog.tags m dw)
    (hsn : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (_hse : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hroom : sn + 3 ≤ se)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (_hlk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hss1 : 1 ≤ ss) (hsshw : ss ≤ hw)
    (hres : ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
      m.blocks dw.pbufBid = some pblk0 →
      TwoBlkMut m m4 dw.stBid dw.pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
      (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
        pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
        pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("cc", .int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r, stack := [], mem := m4, os := os }
        [.expr (.assign .eq (.var "bflush")
          (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } slowTallyBlock := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  unfold slowTallyBlock
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold slowCcDecl slowCcInit
  rw [vcDeclList_reg_expr_mk, vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  obtain ⟨u, hu⟩ := hwbytes (ss - 1) (by omega)
  have hS1 : (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ss)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))).toNat = ss - 1 := by
    rw [show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 from by decide]
    show (BitVec.ofInt 32 ((BitVec.ofNat 32 ss).toNat : Int) - BitVec.ofInt 32 1).toNat = ss - 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32, BitVec.ofInt_natCast, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (BitVec.ofInt 32 1).toNat = 1 from rfl, Nat.mod_eq_of_lt hss32]
    omega
  have hss_tn : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hss32
  simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, hS1]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ss - 1) (by omega) hu
  rw [show (((0 : Nat) : Int) + ((ss - 1 : Nat) : Int)).toNat = ss - 1 by omega, hrv]
  dsimp only
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u8) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  generalize hccv : BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 v) = ccv
  -- facts for the three `sym_buf` pushes (as in `_tr_tally`)
  have hsymBuf_rd0 : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  obtain ⟨_, hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl hsn
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb0 hrw0 hsz0 hba0 hp0 hprw0 (by omega) (by omega) (by omega) hsymBuf_rd0 hsn_rd0
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk0 hsb0
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk0 hp0; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans hrw0) (hms1.1.symm ▸ hsz0) (hms1.2.2.2.2.symm ▸ hba0)
    hp1 (hmp1.2.2.1.trans hprw0) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk0 hsb0
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk0 hp0; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  have hcc_l : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "cc" =
      some (.int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  refine vcD_symBuf_push_byte_bl (u := ccv) (k := .u8) (w := ccv)
    (by rw [show valIntNum IntKind.u8 ccv = (ccv.toNat : Int) from rfl, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans hrw0) (hms2.1.symm ▸ hsz0) (hms2.2.2.2.2.symm ▸ hba0)
    hp2 (hmp2.2.2.1.trans hprw0) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm03 := htbm02.trans htbm23
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm03.blk1Rel sblk0 hsb0
  dsimp only [DeflateSymTreeInv] at hsym_inv
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn, Option.some.injEq] at hsn_s; subst sn_s
  rw [hp0, Option.some.injEq] at hpb_s; subst pb_s
  have hcc_lt : ccv.toNat < 256 := ccv.isLt
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hF_le := symLtreeFreq_le_bl pblk0 litBuf (sn / 3) ccv.toNat
  have hrd3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat))) := by
    rw [Nat.add_zero, htbm03.readVal1_nat_unchanged hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)]
    exact hlt_rd0 _ (by omega)
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := ccv.toNat) (foff := 0)
    (oldV := symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat)
    h.prog_tags_eq rfl hsz_ct hsb3 (hms3.2.2.1.trans hrw0)
    (by rw [hms3.2.2.2.2]; omega) (by decide)
    (by rw [hms3.1]; omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq hs_r' hsb3 fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion
      ⟨rfl, rfl, rfl, .u8, ccv, rfl, by simp [IntKind.signed]⟩)
    hrd3 (fun m4 hbm34 hrd4 => ?_)
  have htbm04 := htbm03.trans (TwoBlkMut.of_blkMut1 hne hbm34)
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  refine hres m4 ccv litBuf pblk0 hlb_m hp0 (htbm04.mono ?_ ?_) ?_ hrd4 ?_
  · rintro i (((h1 | h1) | h1) | h1)
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · obtain ⟨a1, a2⟩ := h1; exact Or.inr ⟨by omega, by omega⟩
  · rintro i (((h1 | h1) | h1) | h1)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact h1.elim
  · rw [hbm34.readVal_unchanged hsb3 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn_rd3
  · intro pblk4 hp4
    obtain ⟨_, hp4_3, _, hbp34⟩ := (TwoBlkMut.of_blkMut1 hne hbm34).blk2Rel pblk3 hp3
    rw [hp4, Option.some.injEq] at hp4_3; subst hp4_3
    refine ⟨?_, ?_, ?_⟩
    · rw [hbp34 _ id, hbp23 _ (by omega), hbp12 _ (by omega)]; simpa using hb0_1
    · rw [hbp34 _ id, show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega)]; simpa using hb1_2
    · rw [hbp34 _ id, show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega]; simpa using hb2_3




def dbQ1_maFlushIf : AnnStmt :=
  .ifStmt (.var "bflush") (.block [.block (fbOnlyList 0)]) none

def dbQ1_maInc : AnnStmt := .expr (.incDec .postInc ((CExpr.var "s").arrow "strstart"))
def dbQ1_maDec : AnnStmt := .expr (.incDec .postDec ((CExpr.var "s").arrow "lookahead"))
def dbQ1_maAvail : AnnStmt :=
  .ifStmt (.binary .eq (((CExpr.var "s").arrow "strm").arrow "avail_out") (.lit 0))
    (.returnStmt (some (.var "need_more"))) none

theorem dbQ1_maT_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowArmMaT prog gEnv m0 os0 insInv insMeas =
      .block [slowTallyBlock, dbQ1_maFlushIf, dbQ1_maInc, dbQ1_maDec, dbQ1_maAvail] := rfl

/-- The exit of the arm (after `strstart++; lookahead--`): `avail_out` test. -/
def dbQ1_MaExit (prog : Prog) (K : ContPost) (r : RegEnv) (stBid : BlockId) (mE : Mem) (osE : OSState) : Prop :=
  ∃ sb soff aO, readField? prog.tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    (0 < aO → K.normal { regs := r, stack := [], mem := mE, os := osE }) ∧
    (aO = 0 → K.onReturn (.int .u32 0) mE osE)

/-- `strstart++; lookahead--` from memory `m` (with the state-block facts), then `dbQ1_MaExit`. -/
def dbQ1_MaIncObl (prog : Prog) (K : ContPost) (r : RegEnv) (stBid : BlockId) (m : Mem) (os : OSState)
    (ss look : Nat) : Prop :=
  (∃ sblk, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0) ∧
  Sem.readVal prog.tags m stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
  Sem.readVal prog.tags m stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 look)) ∧
  1 ≤ look ∧ look < 2 ^ 32 ∧
  ∀ m7, BlkMut m m7 stBid (fun i => (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    dbQ1_MaExit prog K r stBid m7 os

theorem dbQ1_incAvail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m4 : Mem} {os : OSState} {stBid : BlockId} {ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy)) (hreg_nm : r.lookup "need_more" = none)
    {K0 : ContPost} (hI : dbQ1_MaIncObl prog K0 r stBid m4 os ss look)
    (hKN : ∀ mE, K0.normal { regs := r, stack := [], mem := mE, os := os } →
      K.normal { regs := r, stack := [], mem := mE, os := os })
    (hKR : ∀ mE, K0.onReturn (.int .u32 0) mE os → K.onReturn (.int .u32 0) mE os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m4, os := os } [dbQ1_maInc, dbQ1_maDec, dbQ1_maAvail] := by
  obtain ⟨⟨sblk, hsb, hrw, hsz, hba⟩, hss, hlk, hlk1, hlk32, hk⟩ := hI
  have hok := internalStateLayoutOK_of_init h
  rw [vcStmtListGen_cons_mk, dbQ1_maInc, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 ss) hs_r
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hba hss (fun m2 hbm2 hrd2 => ?_)
  dsimp only
  rw [vcStmtListGen_cons_mk, dbQ1_maDec, vcStmtGen_expr_mk]
  obtain ⟨s2, hs2, hm2, _⟩ := hbm2.blkRel sblk hsb
  have hlk2 : Sem.readVal prog.tags m2 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [hbm2.readVal_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega)]
    exact hlk
  have hlk_tn : (BitVec.ofNat IntKind.u32.bits look).toNat = look := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlk32
  refine vc_stField_postDec_u32 (fld := "lookahead") (off := 180) (oldV := BitVec.ofNat IntKind.u32.bits look) hs_r
    (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs2 (hm2.2.2.1.trans hrw) (by rw [hm2.1]; exact hsz)
    (by rw [hm2.2.2.2.2]; exact hba) hlk2 (by rw [hlk_tn]; omega) (fun m3 hbm3 hrd3 => ?_)
  dsimp only
  have hrd2' : Sem.readVal prog.tags m3 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ss + 1))) := by
    rw [hbm3.readVal_nat_unchanged hs2 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega), hrd2]
    exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) ss 1)
  have hrd3' : Sem.readVal prog.tags m3 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (look - 1))) := by
    rw [hrd3, hlk_tn]; rfl
  obtain ⟨sb, soff, aO, hstrm, hao, hN, hR⟩ := hk m3 ((hbm2.trans hbm3).mono (fun i hi => by
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr hi)) hrd2' hrd3'
  rw [vcStmtListGen_singleton_mk, dbQ1_maAvail]
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hao32, hao_rf⟩ := readField?_u32_of_readNatField?_bl hokz rfl (by zlib_schema_field_tac) rfl hao
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_strm_fb h hs_r (by decide) hstrm (by zlib_schema_field_tac) (by decide) hao_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hao32, u32_zero_bl]
  by_cases hz : aO = 0
  · rw [cmpOrd_eq_true (by omega)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hreg_nm rfl (by decide) enumConst_need_more ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
    · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
    simp only [SymState.exitFn_of_stack_nil]
    exact hKR _ (hR hz)
  · rw [cmpOrd_eq_false (by omega)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hc => False.elim (hc rfl), fun _ => hKN _ (hN (by omega))⟩

/-- `FLUSH_BLOCK_ONLY(s, 0)` from memory `m`, then `dbQ1_MaIncObl` (the `fbOnlyList_vc` premises). -/
def dbQ1_MaFlushObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost) (r : RegEnv)
    (stBid : BlockId) (m : Mem) (os : OSState) (ss look : Nat) : Prop :=
  ∃ (winBid : BlockId) (bs : Int) (ssB : Nat),
    readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs ∧
    bs ≤ ssB ∧ (ssB : Int) - bs < 2 ^ 32 ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ssB ∧
    (∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int))) ∧
    ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ssB : Int) - bs →
      TrFlushBlockPreLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 0)] ∧
      ∀ m1 os1, TrFlushBlockPostLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 0)] .void m1 os1 →
        ∃ sblk1 sb soff, m1.blocks stBid = some sblk1 ∧ sblk1.perm = .rw ∧ 5968 ≤ sblk1.size ∧
          sblk1.baseAddr.toNat % 8 = 0 ∧
          readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ssB ∧
          ∀ m2, BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
            Sem.readVal prog.tags m2 stBid (Int64.ofNat 152) (.int .i64) =
              some (.int .i64 (BitVec.ofInt 64 ssB)) →
            readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
            FlushPendingPreLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff] ∧
            ∀ rv m3 os3, FlushPendingPostLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
              dbQ1_MaIncObl prog K r stBid m3 os3 ss look

/-- Facts at the arm's entry memory `m6` used by the `_tr_tally_lit` VC. -/
def dbQ1_MaFacts (prog : Prog) (m6 : Mem) (dw : DeflateWitness) (sn se ss6 look6 : Nat) : Prop :=
  ∃ (litBuf hw : Nat) (sblk0 wblk pblk0 : Machine.Block),
    dw.stBid ≠ dw.pbufBid ∧
    m6.blocks dw.stBid = some sblk0 ∧ sblk0.perm = .rw ∧ 5968 ≤ sblk0.size ∧ sblk0.baseAddr.toNat % 8 = 0 ∧
    readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
    m6.blocks dw.winBid = some wblk ∧ hw ≤ wblk.size ∧ (∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) ∧
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
    readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_buf" =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
    128 ≤ litBuf ∧ litBuf ≤ 32768 ∧ se = (litBuf - 1) * 3 ∧
    m6.blocks dw.pbufBid = some pblk0 ∧ pblk0.perm = .rw ∧ 4 * litBuf ≤ pblk0.size ∧
    DeflateSymTreeInv prog.tags m6 dw ∧
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_end" = some se ∧ sn + 3 ≤ se ∧
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss6 ∧
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look6 ∧
    1 ≤ ss6 ∧ ss6 ≤ hw

/-- After `_tr_tally_lit` (memory `m4`): the two `bflush` branches. -/
def dbQ1_MaCont (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost) (r' : RegEnv)
    (m6 : Mem) (os : OSState) (dw : DeflateWitness) (sn se ss6 look6 : Nat) : Prop :=
  ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
    m6.blocks dw.pbufBid = some pblk0 →
    TwoBlkMut m6 m4 dw.stBid dw.pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
    (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
      pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
      pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
    (sn + 3 ≠ se → dbQ1_MaIncObl prog K (r'.set "bflush" (.int .i32 0) (.int .i32)) dw.stBid m4 os ss6 look6) ∧
    (sn + 3 = se →
      dbQ1_MaFlushObl prog gEnv m0 os0 K (r'.set "bflush" (.int .i32 1) (.int .i32)) dw.stBid m4 os ss6 look6)

/-- Narrowed (entry facts): the facts at `m6` exist. -/
def dbQ1_MaFactsObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    ∃ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid ∧ dbQ1_MaFacts prog m6 dw sn se ss6 look6

/-- Narrowed (the arm's semantics after the tally): for every fact set at `m6`. -/
def dbQ1_MaContObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    dbG7_LmDist prog m m6 stBid ss ml ml6 →
    ∀ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid → dbQ1_MaFacts prog m6 dw sn se ss6 look6 →
      dbQ1_MaCont prog gEnv m0 os0 K r' m6 os dw sn se ss6 look6

theorem dbQ1_maArm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hF : dbQ1_MaFactsObl prog gEnv m0 os0) (hC : dbQ1_MaContObl prog gEnv m0 os0) :
    dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD
  obtain ⟨dw, sn, se, ss6, look6, hst, hfacts⟩ := hF K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6
    hctx hpost hnp hma
  have hk := hC K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6
    look6 hst hfacts
  obtain ⟨litBuf0, hw, sblk0, wblk, pblk00, hne, hsb0, hrw0, hsz0, hba0, r_win, hwb,
    hwsz, hwbytes, hlb_m, hsymBuf_f, hlb_lo, hlb_hi, hse_eq, hp0, hprw0, hpsz0, hsym_inv, hsn, hse, hroom, hss6,
    hlk6, hss1, hsshw⟩ := hfacts
  subst hst
  obtain ⟨hl1, hl2, hr0, hs0, hL, hmid, _, _, _, _, _, hL', _, hr', _⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  obtain ⟨vbf, hbf0⟩ := hmid.2.2.2.1
  have hbf : r'.lookup "bflush" = some (vbf, .int .i32) := (hr' _ (by decide)).trans hbf0
  have hreg : ∀ x, x ∉ fastScratch → x ≠ "hash_head" → r'.lookup x = (slowRegs0S dw.stBid flush).lookup x :=
    fun x h1 h2 => by rw [hr' x h2, hmid.2.2.1 x h1, hr0]
  show vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
    (dbP6_KB K L) { regs := r', stack := [], mem := m6, os := os } (slowArmMaT prog gEnv m0 os0 insInv insMeas)
  rw [dbQ1_maT_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine dbQ1_tally_vc h hs_r' hne hsb0 hrw0 hsz0 hba0 r_win hwb hwsz hwbytes hlb_m hsymBuf_f hlb_lo hlb_hi
    hse_eq hp0 hprw0 hpsz0 hsym_inv hsn hse hroom hss6 hlk6 hss1 hsshw
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  obtain ⟨hNF, hFL⟩ := hk m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r') "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r2 : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r') "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r'
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl hse
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    htbm.readField?1_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r2 (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r2 (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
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
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r') "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r'.length 0 =
      { regs := r'.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r'.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r' _ _ (by decide)).trans hs_r'
  have hbfB : (r'.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "bflush" = some (.int .i32 bfv, .int .i32) :=
    RegEnv.lookup_set_eq _ hbf
  rw [vcStmtListGen_cons_mk, dbQ1_maFlushIf, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk, hbfB, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hLr : r'.length = L := hL'
  by_cases hfull : sn + 3 = se
  · have e : bfv = 1 := by rw [← hbfv, cmpOrd_eq_true (by omega)]; decide
    subst e
    refine vcBranch_one_fb ?_
    obtain ⟨winBid, bs, ssB, hbs, hbs0, hlen32, hwin, hssB, hwb, hkF⟩ := hFL hfull
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    unfold fbOnlyList
    rw [vcStmtGen_block_cons_mk]
    refine dbS2_fbOnlyList_vcL (lastV := 0) h hs_rB
      ((RegEnv.lookup_set_ne r' _ _ (by decide)).trans (by rw [hreg _ (by decide) (by decide)]; rfl))
      ((RegEnv.lookup_set_ne r' _ _ (by decide)).trans (by rw [hreg _ (by decide) (by decide)]; rfl))
      hbs hbs0 hlen32 hwin hssB hwb (fun bufPtr sl hb hsl => ?_)
    obtain ⟨hpre, hpost⟩ := hkF bufPtr sl hb hsl
    refine ⟨hpre, fun m1 os1 hp => ?_⟩
    obtain ⟨sblk1, sb1, soff1, a1, a2, a3, a4, a5, hk2⟩ := hpost m1 os1 hp
    refine ⟨sblk1, sb1, soff1, a1, a2, a3, a4, a5, fun m2 hbm hrd => ?_⟩
    obtain ⟨b1, b2, hk3⟩ := hk2 m2 hbm hrd
    refine ⟨b1, b2, fun rv m3' os3 hp3 => ?_⟩
    have hI := hk3 rv m3' os3 hp3
    dsimp only
    rw [SymState.exitBlock_self_bl _ (by simp) rfl, SymState.exitBlock_self_bl _ (by simp) rfl]
    refine dbQ1_incAvail_vc h hs_rB
      ((RegEnv.lookup_set_ne r' _ _ (by decide)).trans (by rw [hreg _ (by decide) (by decide)]; rfl))
      hI (fun mE hN => ?_) (fun mE hR => hR)
    show K.normal _
    rw [SymState.exitBlock_self_bl (L := r'.length) (S := ([] : Env).length) _ (by simp) rfl,
      SymState.exitBlock_self_bl (L := L) (S := 0) _ (by simp [hLr]) rfl]
    exact hN
  · have e : bfv = 0 := by rw [← hbfv, cmpOrd_eq_false (by omega)]; decide
    subst e
    refine vcBranch_zero_fb ?_
    dsimp only
    refine dbQ1_incAvail_vc h hs_rB
      ((RegEnv.lookup_set_ne r' _ _ (by decide)).trans (by rw [hreg _ (by decide) (by decide)]; rfl))
      (hNF hfull) (fun mE hN => ?_) (fun mE hR => hR)
    show K.normal _
    rw [SymState.exitBlock_self_bl (L := r'.length) (S := ([] : Env).length) _ (by simp) rfl,
      SymState.exitBlock_self_bl (L := L) (S := 0) _ (by simp [hLr]) rfl]
    exact hN

/-- `DeflateSymTreeInv` across a change that keeps its four fields, the `pending_buf` block and the
tree counters. -/
theorem dbQ1_symTreeInv_frame {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (h : DeflateSymTreeInv tags m1 dw)
    (hn : ∀ fld, fld ∈ (["lit_bufsize", "sym_next", "opt_len", "static_len"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hrv : ∀ off, 212 ≤ off → off < 5968 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16)) :
    DeflateSymTreeInv tags m2 dw := by
  rcases h with ⟨litBuf, symNext, optLen, staticLen, pblk,
    h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt, hdt, hblt⟩
  refine ⟨litBuf, symNext, optLen, staticLen, pblk, (hn _ (by simp)).trans h1, (hn _ (by simp)).trans h2,
    (hn _ (by simp)).trans h3, (hn _ (by simp)).trans h4, hpbf ▸ hp, ho, hs, hm, hd, ?_, ?_, ?_⟩
  · intro i hi; rw [hrv _ (by omega) (by omega)]; exact hlt i hi
  · intro i hi; rw [hrv _ (by omega) (by omega)]; exact hdt i hi
  · intro i hi; rw [hrv _ (by omega) (by omega)]; exact hblt i hi

private theorem dbQ1_ma_untouched :
    ∀ fd ∈ internalStateSchema.fields, fd.name = "match_available" → ∀ j < fd.sz,
      ¬ ((160 ≤ fd.off + j ∧ fd.off + j < 164) ∨ (176 ≤ fd.off + j ∧ fd.off + j < 180)) := by
  have hall : internalStateSchema.fields.all (fun f => decide (f.name ≠ "match_available") ||
      (decide (168 ≤ f.off) && decide (f.off + f.sz ≤ 172))) = true := by decide
  intro fd hmem hname j hj hP
  have := List.all_eq_true.mp hall fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h1, h2⟩
  · exact h hname
  · omega

theorem dbQ1_maFacts_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbQ1_MaFactsObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hctx0 := hctx
  obtain ⟨sb, soff, dw, sblk, sblk5, hst, hinv, hsbm, hsb5, hmeta5, _, hrf5, hrv5⟩ := dbC3_ctx_frame h hctx0
  subst hst
  obtain ⟨hl1, _, _, _, _, hmid, hlk, hss, _, _, hins, _, _, _, hbm35, _⟩ := hctx
  obtain ⟨_, _, _, _, stB, flB, hl1', _, hspre, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hspre
  obtain ⟨hbm56, _, _, _, _, _, _, _, hma6, ⟨sblk6, hsb6, hrw6, hsz6, hba6⟩, hss6rv, hlk6rv, hlk1, hlk32⟩ := hpost
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  -- the insertion frame `m → m3` (other blocks)
  have hfr1 : ∀ b, b ≠ dw.stBid → b ≠ dw.headBid → b ≠ dw.prevBid → m3.blocks b = m.blocks b := by
    rcases hins with ⟨_, rfl, rfl⟩ | ⟨_, oldHv, hhv, hpost⟩
    · exact fun _ _ _ _ => rfl
    obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold,
      hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', _, _, _, hhash, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', _⟩ := hhash
    have epb : pb = dw.prevBid := by
      have := Option.some.inj (hpv.symm.trans r6'); injection this
    have ehb : hb = dw.headBid := by
      have := Option.some.inj (hhd.symm.trans f6'); injection this
    subst epb ehb
    exact fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1))
  have hblk6 : ∀ b, b ≠ dw.stBid → b ≠ dw.headBid → b ≠ dw.prevBid → m6.blocks b = m.blocks b :=
    fun b h1 h2 h3 => (hbm56.otherEq b h1).trans ((hbm35.otherEq b h1).trans (hfr1 b h1 h2 h3))
  have hwin6 : m6.blocks dw.winBid = m.blocks dw.winBid :=
    hblk6 _ (fun e => hnd.1.1 e.symm) hnd.2.1.2.1 hnd.2.1.1
  have hpbf6 : m6.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    hblk6 _ (fun e => hnd.1.2.2.2 e.symm) (fun e => hnd.2.2.2.1 e.symm) (fun e => hnd.2.2.1.2 e.symm)
  -- field frame `m → m6` outside the lazy-match fields
  have hrf6 : ∀ fld, fld ∉ dbG3_L8 →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf
    rw [hbm56.readField?_unchanged hok hcs hsb5 (fun fd hmem hname j hj hP => dbG3_untouched hf fd hmem hname j hj
      (by unfold dbG3_Mod; rcases hP with h1 | h1 <;> omega))]
    have hf' : fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) := by
      intro hm; apply hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      unfold dbG3_L8; rcases hm with rfl | rfl | rfl | rfl <;> simp
    exact hrf5 fld hf'
  have hnf6 : ∀ fld, fld ∉ dbG3_L8 →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf6 fld hf]
  have hrv6 : ∀ off, 212 ≤ off → off < 5968 → ∀ ty : CTy,
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty
    rw [hbm56.readVal_nat_unchanged hsb5 (by omega) (fun j hj hP => by omega)]
    exact hrv5 off ty (by omega) (fun j hj hP => by omega)
  -- facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, _, _, rwsz, _, _, _, _, _,
    r_win, hwinrw, _, _, _, _, _, hpos⟩
  obtain ⟨bsS, mlS, pmS, maS, ssS, msS, lkS, plS, _, _, _, _, insS, _, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, _, _, _, _, q13, _, q15, c1, c2, c3, c4, c5, c6, c7, c8, _, _, _, _,
    hwb, hwbytes⟩ := hpos
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst ssS lkS
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwinrw
  rw [hwb] at hwb'; cases hwb'
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, snS, seS, _, _, _, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn_m, hse_m, _, _, _, _, hbv_m, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, _, hprw0, hpsz0, _, _, _⟩
  have hsym : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- `match_available = 1` at `m` (not written on the way to `m6`)
  have hma_m : maS = 1 := by
    have h1 : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some (.int .i32 ma6) := by
      rw [← hrf5 "match_available" (by decide)]
      rw [← hbm56.readField?_unchanged hok hcs hsb5 dbQ1_ma_untouched]
      exact hma6
    have h2 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma6.toInt := by
      unfold readIntField?; rw [h1]; rfl
    have e := Option.some.inj (q4.symm.trans h2)
    rcases c7 with h0 | h0
    · subst h0
      exact absurd (BitVec.eq_of_toInt_eq (by rw [← e]; rfl)) hma
    · exact h0
  have hss1 : 1 ≤ ss := c8 hma_m
  -- `sym_next + 3 ≤ sym_end` (the loop extra, via the rest slack)
  have hroom : snS + 3 ≤ seS := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
    obtain ⟨st, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
    exact (dbD1_slack_of_spre2 hspre dw rfl _ _ _ _ _ _ _ _ _ _ _ hsn_m hse_m q5 q1 r5 hbv_m q4 q8 q2 rst r3).1
  have hss32 : ss < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  refine ⟨dw, snS, seS, ss, look, rfl, litBuf, hwS, sblk6, wblk, pblk0,
    DeflateStateInvCore.stBid_ne_pbufBid hinv.1, hsb6, hrw6, hsz6, hba6,
    (hrf6 "window" (by decide)).trans r_win, hwin6.trans hwb, by omega, hwbytes,
    (hnf6 "lit_bufsize" (by decide)).trans hlb_m, (hrf6 "sym_buf" (by decide)).trans hsymBuf_f,
    hlb_lo, hlb_hi, hse_eq, hpbf6.trans hp0, hprw0, by omega,
    dbQ1_symTreeInv_frame hsym (fun fld hm => hnf6 fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide)) hpbf6 (fun off h1 h2 => hrv6 off h1 h2 _),
    (hnf6 "sym_next" (by decide)).trans hsn_m, (hnf6 "sym_end" (by decide)).trans hse_m, hroom,
    readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
      (by simpa [Sem.readVal, CTy.unqual] using hss6rv) hss32,
    readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
      (by simpa [Sem.readVal, CTy.unqual] using hlk6rv) hlk32,
    hss1, by omega⟩

end Zlib.Proof
