import Zlib.Proof.Deflate.Fill.WindowSpec

/-!
# `fill_window` insertion loop (`Zlib.Proof.DeflateFillWindowInsLoop`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

local macro "fw_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "fw_reg_read" : tactic => `(tactic| (
  unfold vcExprR
  fw_reg_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩))

/-- Statements 2–6 of the insertion-loop body (after `UPDATE_HASH`). -/
def fwInsBody : List AnnStmt :=
  match fwInsWhileC with
  | .whileStmt _ (.block (_ :: rest)) => (annotateCStmtListAux {} 0 0 rest).1
  | _ => []

theorem fw_and_val {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ 31) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) &&&
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 (2 ^ k - 1)))).toNat = a % 2 ^ k := by
  have hpk : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  show (BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) &&&
    BitVec.ofInt 32 ((BitVec.ofNat 32 (2 ^ k - 1)).toNat : Int)).toNat = a % 2 ^ k
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact fw_and_mask_mod a k hk ha

theorem fw_cast_pos {a : Nat} (ha : a < 2 ^ 16) :
    vcPureCast? (.typedef "Pos" (.typedef "ush" (.int .u16))) (.int .u32 (BitVec.ofNat 32 a)) =
      some (.int .u16 (BitVec.ofNat 16 a)) := by
  have ha32 : a < 2 ^ 32 := by omega
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
    valIntNum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32, BitVec.ofInt_natCast]

theorem fw_vi32_m1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (-1)) = -1 := by decide

theorem fw_dec_u32 {a : Nat} (ha : a < 2 ^ 32) (h1 : 1 ≤ a) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) +
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (-1))) =
      BitVec.ofNat IntKind.u32.bits (a - 1) := by
  rw [fw_vi32_m1]
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (a - 1)
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : a - 1 < 2 ^ 32)]
  have : (BitVec.ofInt 32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  rw [this]; omega

theorem fw_ins_step_vc {prog : Prog} {mI m : Mem} {osI os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness} {vws vmore vn : Val}
    {vals : FieldVals} {wS : List String} {str ins look wk hsize : Nat} {H : BitVec 32}
    {pblk hblk : Block} {K : ContPost}
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hv_ih : vals "ins_h" = some (.int .u32 H)) (hH : H.toNat < hsize)
    (hv_pv : vals "prev" = some (.ptr dw.prevBid 0))
    (hv_hd : vals "head" = some (.ptr dw.headBid 0))
    (hv_wm : vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1)))) (hwk : wk ≤ 15)
    (hstr : str + 1 < 65536)
    (hpb : m.blocks dw.prevBid = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * 2 ^ wk ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks dw.headBid = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hsize ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hv_ins : vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins))) (hins1 : 1 ≤ ins) (hins32 : ins < 2 ^ 32)
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look))) (hlk : look + ins < 2 ^ 32)
    (hne_sp : dw.stBid ≠ dw.prevBid) (hne_sh : dw.stBid ≠ dw.headBid) (hne_ph : dw.prevBid ≠ dw.headBid)
    (hk : ∀ (hv : BitVec 16) m1 pblk1 m2 hblk2 m3,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) = some (.int .u16 hv) →
      m1.blocks dw.prevBid = some pblk1 →
      BlockWrittenAt pblk pblk1 (Int64.ofNat (2 * (str % 2 ^ wk))) (Mem.encodeInt .u16 hv) →
      MemMutRange m m1 dw.prevBid (2 * (str % 2 ^ wk)) (2 * (str % 2 ^ wk) + 2) →
      Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * (str % 2 ^ wk))) (.int .u16) = some (.int .u16 hv) →
      (∀ j, j ≠ str % 2 ^ wk → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) →
      m2.blocks dw.headBid = some hblk2 →
      BlockWrittenAt hblk hblk2 (Int64.ofNat (2 * H.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 str)) →
      MemMutRange m1 m2 dw.headBid (2 * H.toNat) (2 * H.toNat + 2) →
      Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 str)) →
      (∀ j, j ≠ H.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16)) →
      StructAt prog.tags m3 dw.stBid 0 internalStateSchema true
        (vals.set "insert" (.int .u32 (BitVec.ofNat 32 (ins - 1)))) →
      MemMutRange m2 m3 dw.stBid ((0 : Int64).toInt.toNat + 5932) ((0 : Int64).toInt.toNat + 5932 + 4) →
      (look + (ins - 1) < 3 →
        K.onBreak (SymState.mk (fwStrRegs (str + 1) vws vmore vn dw.stBid) [] m3 os)) ∧
      (3 ≤ look + (ins - 1) →
        K.normal (SymState.mk (fwStrRegs (str + 1) vws vmore vn dw.stBid) [] m3 os))) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      (SymState.mk (fwStrRegs str vws vmore vn dw.stBid) [] m os) fwInsBody := by
  have hstr32 : str < 2 ^ 32 := by omega
  have hmod : str % 2 ^ wk < 2 ^ wk := Nat.mod_lt _ (Nat.two_pow_pos wk)
  dsimp only [fwInsBody, fwInsWhileC, fwS6pre, deflateTU_fn_fill_window, annotateCStmtAux,
    annotateCStmtListAux, fwStrRegs, fwRegs]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  -- `s->prev[str & s->w_mask] = s->head[s->ins_h];`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprL
  shb_read_fld shb
  rw [vcExprR_binary_mk]
  fw_reg_read
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨trivial, ?_⟩
  dsimp only [Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [fw_and_val hstr32 (by omega)]
  rw [evalPtrAdd_u16_even hpb (Nat.le_trans (by omega : 2 * (str % 2 ^ wk) ≤ 2 * 2 ^ wk) hpsz) rfl]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_index_mk]
  shb_read_fld shb
  shb_read_fld shb
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, uIntCTy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [evalPtrAdd_u16_even hhb (Nat.le_trans (by omega : 2 * H.toNat ≤ 2 * hsize) hhsz) rfl]
  dsimp only
  obtain ⟨hv, hhv⟩ := hhd_rd H.toNat hH
  have hrd0 : Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * H.toNat)) posfCTy = some (.int .u16 hv) := by
    rw [← hhv]; simp [Sem.readVal, posfCTy, posCTy, CTy.unqual]
  unfold vcReadHeapPlace
  dsimp only [posfCTy, posCTy] at hrd0
  dsimp only [CTy.unqual, isNonAggRvalTy]
  erw [hrd0]
  refine ⟨rfl, ⟨hblk, hhb⟩, (fun _ hp => by cases hp), ?_⟩
  obtain ⟨m1, pblk1, hwv1, hb1, hwa1, hmut1, hrd_same1, hrd_oth1⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := posfCTy) (k := str % 2 ^ wk) (val := hv)
      hpb hpp hpev (Nat.le_trans (by omega : 2 * (str % 2 ^ wk) + 2 ≤ 2 * 2 ^ wk) hpsz) rfl rfl
  unfold vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, posfCTy, posCTy, isAggTy, CTy.unqual]
  refine ⟨⟨pblk, hpb⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 hv) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only [posfCTy, posCTy] at hwv1
  rw [hwv1]
  refine ⟨⟨_, rfl⟩, ?_⟩
  dsimp only
  -- `s->head[s->ins_h] = (Pos)str;`
  have hm1_st : m1.blocks dw.stBid = m.blocks dw.stBid := hmut1.2.1 dw.stBid hne_sp
  have hm1_hd : m1.blocks dw.headBid = some hblk := (hmut1.2.1 dw.headBid (Ne.symm hne_ph)).trans hhb
  have shb1 : SymHeap1B prog.tags m1 os m1 os dw.stBid 0 internalStateSchema vals [] :=
    SymHeap1B.init (shb.sh.sAt.of_blocks_eq hm1_st)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprL
  shb_read_fld shb1
  shb_read_fld shb1
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, uIntCTy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [evalPtrAdd_u16_even hm1_hd (Nat.le_trans (by omega : 2 * H.toNat ≤ 2 * hsize) hhsz) rfl]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk]
  fw_reg_read
  refine vcCast_of_pure (fw_cast_pos (by omega)) ?_
  obtain ⟨m2, hblk2, hwv2, hb2, hwa2, hmut2, hrd_same2, hrd_oth2⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := posfCTy) (k := H.toNat) (val := BitVec.ofNat 16 str)
      hm1_hd hhp hhev (Nat.le_trans (by omega : 2 * H.toNat + 2 ≤ 2 * hsize) hhsz) rfl rfl
  unfold vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, posfCTy, posCTy, isAggTy, CTy.unqual]
  refine ⟨⟨hblk, hm1_hd⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 (BitVec.ofNat 16 str)) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show ((str : Int) % 65536) = ((str : Nat) : Int) from Int.emod_eq_of_lt (by omega) (by omega),
      BitVec.ofInt_natCast]
  dsimp only [posfCTy, posCTy] at hwv2
  erw [hwv2]
  refine ⟨⟨_, rfl⟩, ?_⟩
  dsimp only
  -- `str++;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  rw [vcExprR_incDec_var_mk]
  fw_reg_simp
  dsimp only [vcIncDecVarCont]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32_c (c := 1) (by omega) fw_vi32_1]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  try fw_reg_simp
  -- `s->insert--;`
  have hm2_st : m2.blocks dw.stBid = m.blocks dw.stBid := (hmut2.2.1 dw.stBid hne_sh).trans hm1_st
  have hs2 := shb.sh.sAt.of_blocks_eq hm2_st
  have hf_ins : internalStateSchema.field? "insert" = some ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  unfold vcExprL
  fw_reg_read
  dsimp only [CTy.unqual, CTy.decay, defStateCTy]
  rw [hs2.layoutOK.fieldLayout?_some (sty := .typedef "deflate_state" (.structTy "internal_state")) rfl hf_ins]
  dsimp only
  unfold vcIncDecPlaceFinish
  obtain ⟨stblk, hstb⟩ := hs2.blk_some
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  erw [hs2.readField hf_ins hv_ins]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_dec_u32 hins32 hins1]
  obtain ⟨m3, hwv3, hs3, hmut3⟩ :=
    hs2.writeField_some hf_ins rfl (v := .int .u32 (BitVec.ofNat 32 (ins - 1))) ⟨_, rfl⟩
  erw [hwv3]
  dsimp only
  -- `if (s->lookahead + s->insert < MIN_MATCH) break;`
  have shb3 : SymHeap1B prog.tags m3 os m3 os dw.stBid 0 internalStateSchema _ [] := SymHeap1B.init hs3
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  shb_read_fld shb3
  shb_read_fld shb3
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32 (by omega) (by omega : ins - 1 < 2 ^ 32)]
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_u32, fw_ua_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [fw_valIntNum_u32 (by omega : look + (ins - 1) < 2 ^ 32), fw_val_u32_3]
  have hkk := hk hv m1 pblk1 m2 hblk2 m3 hhv hb1 hwa1 hmut1 hrd_same1 hrd_oth1 hb2 hwa2 hmut2 hrd_same2 hrd_oth2
    hs3 hmut3
  refine fw_branch_ite (fun hlt => ?_) (fun hge => ?_)
  · rw [vcStmtGen_breakStmt_mk]
    exact hkk.1 (by simp [Sem.cmpOrd] at hlt; omega)
  · exact hkk.2 (by simp [Sem.cmpOrd] at hge; omega)

end Zlib.Proof
