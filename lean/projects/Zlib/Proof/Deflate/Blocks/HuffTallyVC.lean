import Zlib.Proof.Deflate.Blocks.HuffTally

/-!
# `deflate_huff`: VC of the inline `_tr_tally_lit(s, s->window[s->strstart], bflush)` block
(`Zlib.Proof.DeflateBlocksHuffTallyVC`)

`huff_tally_vc` symbolically executes `uch cc = s->window[s->strstart];` and the three
`s->sym_buf[s->sym_next++] = ...` pushes and `s->dyn_ltree[cc].Freq++`, leaving only the final
`bflush = (s->sym_next == s->sym_end);` (and the block exit) as the residual hypothesis `hres`, which
receives the exact memory effect (`TwoBlkMut` footprint, new `sym_next`, the bumped frequency, the three
appended bytes) in the form consumed by `deflateSymTreeInv_tally_lit` / `deflateStateInvCore_emit`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem hb_int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n).symm

theorem hb_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {o : Nat} {d : Int}
    (hb : m.blocks b = some blk) (hel : el.unqual = .int .u8) (ho : o ≤ blk.size)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int)) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofNat o)) el d =
      some (.ptr b (Int64.ofNat ((o : Int) + d).toNat)) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  have hoff := int64_ofNat_toInt_dw (n := o) (by omega)
  unfold Sem.evalPtrAdd
  by_cases hz : (d == 0 && cfg.allowAddZeroAny) = true
  · have hd : d = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact hz.1
    subst hd
    simp only [hz, ↓reduceIte, Int.add_zero, Int.toNat_natCast]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [hmax, hoff]
    have h2 : (0 ≤ (o : Int) + d * 1 && (o : Int) + d * 1 ≤ (blk.size : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hb, h2, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
    rw [hb_int64_ofNat_eq_ofInt, Int.toNat_of_nonneg h0, Int.mul_one]

theorem hb_readVal_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {k : Nat}
    {u : UInt8} {ty : CTy} (hty : ty.unqual = .int .u8)
    (hb : m.blocks b = some blk) (hk : k < blk.size) (hu : blk.bytes k = .byte u) :
    ∃ v : BitVec 8, Sem.readVal tags m b (Int64.ofNat k) ty = some (.int .u8 v) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff := int64_ofNat_toInt_dw (n := k) (by omega)
  have hnat : (Int64.ofNat k).toInt.toNat = k := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds blk (Int64.ofNat k) 1 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes b (Int64.ofNat k) 1 = some [blk.bytes (k + 0)] at hrb
  rw [Nat.add_zero, hu] at hrb
  have hal : Mem.isAligned blk (Int64.ofNat k) 1 = true := by
    simp [Mem.isAligned, hoff, Nat.mod_one]
  unfold Sem.readVal
  simp only [hty, CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb]
  have halu : Mem.isAligned blk (Int64.ofNat k) IntKind.u8.align = true := hal
  simp only [halu, guard_true]
  have hb1 : IntKind.u8.bytes = 1 := rfl
  rw [hb1, hrb]
  exact ⟨_, rfl⟩


def huffTallyBlock : AnnStmt :=
  .block [.decl ⟨"cc", CTy.typedef "uch" (CTy.int IntKind.u8), false,
      some (InitVal.expr (.paren (.index (.arrow (.var "s") "window") (.arrow (.var "s") "strstart"))))⟩,
    .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
      (.lit 0)),
    .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
      (.lit 0)),
    .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
      (.var "cc")),
    .expr (.incDec .postInc (.member (.member (.index (.arrow (.var "s") "dyn_ltree") (.var "cc")) "fc") "freq")),
    .expr (.assign .eq (.var "bflush")
      (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))]

theorem huffTallyBlock_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (match huffRest2 prog gEnv m0 os0 with | [a, _, _, _] => a | _ => .nop) = huffTallyBlock := rfl

theorem huff_tally_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {sn se ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsn : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hse : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hroom : sn + 3 ≤ se)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk1 : 1 ≤ look)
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
      { regs := r, stack := [], mem := m, os := os } huffTallyBlock := by
  have hok := internalStateLayoutOK_of_init h
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  -- window read
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, _, _, _, _, _, _, r_win, hwinrw,
    _, _, _, _, _,
    _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk, _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, q15,
    _, e2, e3, e4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e5 e7
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  unfold huffTallyBlock
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk,
    vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwinrw
  rw [hwb] at hwb'; cases hwb'
  obtain ⟨u, hu⟩ := hwbytes ssS (by omega)
  have hss_tn : (BitVec.ofNat IntKind.u32.bits ssS).toNat = ssS := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hss32
  simp only [CTy.decay, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.false_eq_true,
    ↓reduceIte, hss_tn]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ssS) (by omega) hu
  rw [show (((0 : Nat) : Int) + (ssS : Int)).toNat = ssS by omega, hrv]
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
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, hma0_m, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  rw [hsn, Option.some.injEq] at hsn0_m; subst sn0; rw [hse, Option.some.injEq] at hse0_m; subst se0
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
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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

end Zlib.Proof
