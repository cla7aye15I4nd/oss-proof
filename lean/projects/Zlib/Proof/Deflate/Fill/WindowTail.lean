import Zlib.Proof.Deflate.Fill.Window

/-!
# `fill_window` trailing `high_water` zero-initialisation segment (`Zlib.Proof.DeflateFillWindowTail`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The annotated trailing `if (s->high_water < s->window_size) { ... }` statement. -/
def fwTailAnn : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, _, t] => (annotateCStmtAux {} 0 0 t).1
  | _ => .nop

theorem fw_valIntNum_u64 {a : Nat} (ha : a < 2 ^ 64) :
    valIntNum IntKind.u64 (BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 a))) = (a : Int) := by
  show ((BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int)).toNat : Int) = a
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ha]

theorem fw_branch_ite {c : Bool} {Kt Kf : Prop} (ht : c = true → Kt) (hf : c = false → Kf) :
    vcBranch (.int .i32 (if c = true then 1 else 0)) Kt Kf := by
  rw [vcBranch_int]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd rfl h, fun _ => hf rfl⟩
  · simp only [↓reduceIte]
    exact ⟨fun _ => ht rfl, fun h => absurd (by decide) h⟩

theorem fw_cast_u32_ulg {a : Nat} (ha : a < 2 ^ 32) :
    vcPureCast? (.typedef "ulg" (.int .u64)) (.int .u32 (BitVec.ofNat 32 a)) =
      some (.int .u64 (BitVec.ofNat 64 a)) := by
  have ha64 : a < 2 ^ 64 := by omega
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
    valIntNum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.ofInt_natCast]

theorem fw_add_u32_u64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) +
      BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  show BitVec.ofInt 64 ((BitVec.ofNat 32 a).toNat : Int) + BitVec.ofInt 64 ((BitVec.ofNat 64 b).toNat : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), BitVec.ofNat_add]

theorem fw_add_u64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 a)) +
      BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  show BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int) + BitVec.ofInt 64 ((BitVec.ofNat 64 b).toNat : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.ofNat_add]

theorem fw_u32_to_u64 {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.ofNat IntKind.u64.bits (BitVec.ofNat IntKind.u32.bits a).toNat = BitVec.ofNat 64 a := by
  show BitVec.ofNat 64 ((BitVec.ofNat 32 a).toNat) = BitVec.ofNat 64 a
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem fw_zero_byte : MemByte.byte (UInt8.ofNat ((0 : BitVec 32).toNat % 256)) = MemByte.byte 0 := rfl

theorem fw_ofInt_toNat64 (bv : BitVec 64) : BitVec.ofInt 64 (bv.toNat : Int) = bv := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fw_add_u64_258 {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 a)) +
      BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258)) =
      BitVec.ofNat 64 (a + 258) := by
  have h258 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258) = ((258 : Nat) : Int) := by decide
  rw [h258]
  show BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int) + BitVec.ofInt 64 ((258 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), BitVec.ofNat_add]

theorem fw_cast_ulg_self (bv : BitVec IntKind.u64.bits) :
    vcPureCast? (.typedef "ulg" (.int .u64)) (.int .u64 bv) = some (.int .u64 bv) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

local macro "fw_cmp_u64 " ha:term " , " hb:term : tactic => `(tactic| (
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u64.usualArith .u64 = .u64 from rfl, fw_valIntNum_u64 $ha, fw_valIntNum_u64 $hb]))

local macro "fw_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem fw_sub_u64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 a)) -
      BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  show BitVec.ofInt 64 ((BitVec.ofNat 64 a).toNat : Int) - BitVec.ofInt 64 ((BitVec.ofNat 64 b).toNat : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem fw_truthy_cmp {op : BinOp} {x y : Int} {P : Prop} (h : Sem.cmpOrd op x y = true ↔ P) :
    vcTruthy (.int .i32 (if Sem.cmpOrd op x y = true then 1 else 0)) = some P := by
  unfold vcTruthy
  by_cases hc : Sem.cmpOrd op x y = true
  · simp only [hc, ↓reduceIte, Option.some.injEq]
    exact propext ⟨fun _ => h.mp hc, fun _ => by decide⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    exact propext ⟨fun h0 => absurd rfl h0, fun hp => absurd (h.mpr hp) hc⟩

theorem fw_val_258 :
    valIntNum IntKind.u64 (BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258))) =
      258 := by decide

theorem fw_258_bv : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 258).toInt = 258#64 := by
  rfl

theorem fw_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {el : CTy} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + k ≤ blk.size)
    (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el k =
      some (.ptr b (Int64.ofInt (off.toInt + k))) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  unfold Sem.evalPtrAdd
  rw [hmax]
  have h2 : (0 : Int) ≤ off.toInt + (k : Int) * (1 : Int) ∧ off.toInt + (k : Int) * (1 : Int) ≤ (blk.size : Int) := by omega
  simp only [hb, h2, Option.bind_eq_bind, Option.bind_some,
    guard, ↓reduceIte, Option.pure_def, decide_true, Bool.and_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · by_cases hallow : cfg.allowAddZeroAny = true <;> simp [hallow]
  · have hzero : (((k : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hk_ne : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
      simp [hk_ne]
    simp [hzero]

theorem fw_cast_u64_u32 {a : Nat} (ha : a < 2 ^ 32) :
    vcPureCast? (.int .u32) (.int .u64 (BitVec.ofNat 64 a)) = some (.int .u32 (BitVec.ofNat 32 a)) := by
  have ha64 : a < 2 ^ 64 := by omega
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
    valIntNum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64, BitVec.ofInt_natCast]

def fwRegs (vws vmore vn : Val) (stBid : BlockId) : RegEnv :=
  [("wsize", vws, uIntCTy), ("more", vmore, .int .u32), ("n", vn, .int .u32),
   ("s", .ptr stBid 0, .ptr defStateCTy)]

theorem fw_tail_vc {prog : Prog} {gEnv : Env} {m0 mI m1 : Mem} {os0 osI os : OSState}
    {contracts : ContractEnv} {dw : DeflateWitness} {vws vmore vn : Val}
    {vals : FieldVals} {wS : List String} {strstart look hw winSize : Nat} {wblk : Block}
    {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (shb : SymHeap1B prog.tags mI osI m1 os dw.stBid 0 internalStateSchema vals wS)
    (hv_hw : vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)))
    (hv_ws : vals "window_size" = some (.int .u64 (BitVec.ofNat 64 winSize)))
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hfit : strstart + look ≤ winSize) (hhw : hw ≤ winSize) (hws : winSize ≤ 65536)
    (hwb : m1.blocks dw.winBid = some wblk) (hwperm : wblk.perm = .rw) (hwsz : winSize ≤ wblk.size)
    (hne : dw.stBid ≠ dw.winBid)
    (hk0 : fwHighWater winSize (strstart + look) hw = hw →
      k.normal { regs := fwRegs vws vmore vn dw.stBid, stack := [], mem := m1, os := os })
    (hk1 : hw < winSize → hw < strstart + look + 258 →
      ∀ m2 m3 wblk2, m1.nextBlock ≤ m2.nextBlock →
      (∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x) →
      m2.blocks dw.winBid = some wblk2 →
      BlockWrittenAt wblk wblk2 (Int64.ofInt ((fwZeroRange winSize (strstart + look) hw).1 : Int))
        (List.replicate (fwZeroRange winSize (strstart + look) hw).2 (.byte 0)) →
      SymHeap1B prog.tags m2 os m3 os dw.stBid 0 internalStateSchema
        (vals.set "high_water" (.int .u64 (BitVec.ofNat 64 (fwHighWater winSize (strstart + look) hw))))
        ["high_water"] →
      k.normal { regs := fwRegs vws vmore vn dw.stBid, stack := [], mem := m3, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void k
      { regs := fwRegs vws vmore vn dw.stBid, stack := [], mem := m1, os := os } fwTailAnn := by
  dsimp only [fwTailAnn, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  shb_read_fld shb
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
  have hws64 : winSize < 2 ^ 64 := by omega
  have hhw64 : hw < 2 ^ 64 := by omega
  rw [fw_valIntNum_u64 hhw64, fw_valIntNum_u64 hws64]
  refine ⟨trivial, fw_branch_ite (fun hlt => ?_) (fun hge => ?_)⟩
  · -- `high_water < window_size`
    have hlt' : hw < winSize := by simpa [Sem.cmpOrd] using hlt
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk,
      vcExprR_binary_mk]
    shb_read_fld shb
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    shb_read_fld shb
    have hlk32 : look < 2 ^ 32 := by omega
    have hss32 : strstart < 2 ^ 32 := by omega
    refine vcCast_of_pure (fw_cast_u32_ulg hlk32) ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
    rw [show IntKind.u32.usualArith .u64 = .u64 from rfl]
    refine ⟨fun h => absurd h (by decide), ?_⟩
    rw [fw_add_u32_u64 hss32 hlk32]
    refine vcCast_of_pure (fw_cast_ulg_self _) ?_
    simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
    refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
      trivial, ⟨_, rfl⟩, fun curr_bv hcurr_bv => ?_⟩
    subst hcurr_bv
    rw [vcDeclList_nil_mk, contPost_normal_mk]
    rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
    simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
    refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
      trivial, ?_⟩
    try rw [contPost_normal_mk]
    have hcur64 : strstart + look < 2 ^ 64 := by omega
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    shb_read_fld shb
    unfold vcExprR
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    fw_cmp_u64 hhw64 , hcur64
    refine ⟨trivial, fw_branch_ite (fun hlt2 => ?_) (fun hge2 => ?_)⟩
    · have hlt2' : hw < strstart + look := by simp [Sem.cmpOrd] at hlt2; omega
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
      unfold vcExprDiscard
      fw_reg_simp
      rw [vcExprR_binary_mk]
      shb_read_fld shb
      unfold vcExprR
      fw_reg_simp
      dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
      refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
      rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rw [fw_sub_u64 hws64 (by omega)]
      refine ⟨by simp, rfl, ?_⟩
      refine ⟨trivial, ?_⟩
      dsimp only [Sem.assignOpToBin?]
      refine vcCast_of_pure (fw_cast_ulg_self _) ?_
      refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
      subst hnv
      have hcw : strstart + look ≤ winSize := hfit
      refine vcStmtListGen_if_reg_none "init" (258 < winSize - (strstart + look))
        (vt := .int .u64 (BitVec.ofNat 64 258))
        (vf := .int .u64 (BitVec.ofNat 64 (winSize - (strstart + look))))
        (ty := .typedef "ulg" (.int .u64)) rfl ?_ ?_ ?_
      · rw [vcExprR_binary_mk]
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        rw [vcExprR_lit_mk]
        unfold vcBinary vcIntBinOp
        dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
        rw [show IntKind.u64.usualArith .i32 = .u64 from rfl]
        refine ⟨trivial, rfl, ?_⟩
        rw [fw_valIntNum_u64 (by omega), fw_val_258]
        exact fw_truthy_cmp (by unfold Sem.cmpOrd; simp only [decide_eq_true_eq]; omega)
      · intro _
        rw [vcStmtGen_expr_mk]; vc_steps
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [fw_258_bv]
        exact rfl
      · have hite : (if 258 < winSize - (strstart + look) then Val.int .u64 (BitVec.ofNat 64 258)
            else Val.int .u64 (BitVec.ofNat 64 (winSize - (strstart + look)))) =
            Val.int .u64 (BitVec.ofNat 64 (min (winSize - (strstart + look)) 258)) := by
          split
          · rw [Nat.min_eq_right (by omega)]
          · rw [Nat.min_eq_left (by omega)]
        rw [hite]
        fw_reg_simp
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
        unfold vcExprDiscard; rw [vcExprR_call_mk]
        refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memset_not_global memset_not_enum
          h.prog_fnProtos_memset ?_
        dsimp only [CTy.unqual]; rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold vcCallArgs
        rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
        shb_read_fld shb
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        have hcur_nat : (BitVec.ofNat 64 (strstart + look)).toNat = strstart + look :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]
        have hadd_w := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
          (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := strstart + look)
          hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
        unfold vcBinary Sem.applyBinary
        simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
          Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
          Option.map]
        erw [hcur_nat]
        rw [hadd_w]
        dsimp only
        unfold vcCallArgs
        rw [vcExprR_lit_mk]
        unfold vcCallArgs
        rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk]
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        have hinit32 : min (winSize - (strstart + look)) 258 < 2 ^ 32 := by omega
        refine vcCast_of_pure (fw_cast_u64_u32 hinit32) ?_
        unfold vcCallArgs
        simp only [List.nil_append, List.cons_append]
        have hlen_nat : (BitVec.ofNat 64 (min (winSize - (strstart + look)) 258)).toNat =
            min (winSize - (strstart + look)) 258 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hoff_eq : Int64.ofInt (Int64.toInt 0 + ((strstart + look : Nat) : Int)) =
            Int64.ofInt ((strstart + look : Nat) : Int) := by
          rw [show Int64.toInt 0 = 0 from rfl, Int.zero_add]
        have hco : Sem.coerceCallArgs m1
            (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).paramTys
            (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).variadic
            [(Val.ptr dw.winBid (Int64.ofInt (Int64.toInt 0 + ((strstart + look : Nat) : Int))),
                (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
              (Sem.ofIntCast IntKind.i32 0, CTy.int IntKind.i32),
              (Val.int IntKind.u32 (BitVec.ofNat 32 (min (winSize - (strstart + look)) 258)), CTy.int IntKind.u32)] =
            some [.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)), .int .i32 0,
              .int .u64 (BitVec.ofNat 64 (min (winSize - (strstart + look)) 258))] := by
          have hp_ms : (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).paramTys =
            [.ptr .void, .int .i32, .int .u64] := rfl
          have hv_ms : (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).variadic =
            false := rfl
          rw [hp_ms, hv_ms, hoff_eq]
          simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
            BitVec.ofInt_natCast]
          exact congrArg _ (fw_u32_to_u64 hinit32)
        rw [hco]; dsimp only
        have hcur63 : strstart + look < 2 ^ 63 := by omega
        have hoff_toInt : (Int64.ofInt ((strstart + look : Nat) : Int)).toInt = ((strstart + look : Nat) : Int) :=
          int64_ofInt_toInt (by omega) (by omega)
        have hwr : Libc.validWritableRange m1 dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int))
            (BitVec.ofNat 64 (min (winSize - (strstart + look)) 258)).toNat = true := by
          rw [hlen_nat, validWritableRange_iff]
          refine ⟨wblk, hwb, hwperm, inBounds_iff.mpr ⟨by rw [hoff_toInt]; omega, ?_⟩⟩
          rw [hoff_toInt, Int.toNat_natCast]; omega
        refine ⟨⟨dw.winBid, _, 0, _, rfl, hwr⟩, ?_⟩
        intro rv_ms m2 os2 hpo_ms
        rcases hpo_ms with ⟨bd', od', c', n', hargs_ms, _, hos_ms, hnext2, hother2, hwr2⟩
        subst os2
        injection hargs_ms with e0 t1; injection e0 with e_bd e_od
        injection t1 with e1 t2; have e_c := eq_of_heq (Val.int.inj e1).2
        injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
        subst bd' od' c' n'
        obtain ⟨wblk2, hwb2, hwa2⟩ := hwr2 wblk hwb
        rw [hlen_nat] at hwa2
        have hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid := hother2 dw.stBid hne
        have shb2 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema vals [] :=
          SymHeap1B.init (shb.sh.sAt.of_blocks_eq hm2_st)
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        shb_write_lhs shb2
        rw [vcExprR_binary_mk]
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        unfold vcBinary vcIntBinOp
        dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
        rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
        refine ⟨fun h => absurd h (by decide), ?_⟩
        rw [fw_add_u64 hcur64 (by omega)]
        shb_eq_step shb2 , "high_water"
        simp only [symState_exitBlock_mk, fwRegs, List.length, freeStack_nil, List.drop, List.take, List.map,
          Nat.sub_self]
        have hzr : fwZeroRange winSize (strstart + look) hw =
            (strstart + look, min (winSize - (strstart + look)) 258) := by
          simp [fwZeroRange, hlt', hlt2']
        have hhwv : fwHighWater winSize (strstart + look) hw =
            strstart + look + min (winSize - (strstart + look)) 258 := by
          simp [fwHighWater, hlt', hlt2']
        exact hk1 hlt' (by omega) m2 _ wblk2 hnext2 hother2 hwb2 (by rw [hzr]; exact hwa2)
          (by rw [hhwv, ← fw_ofInt_toNat64 (BitVec.ofNat 64 (strstart + look + min (winSize - (strstart + look)) 258))]
              exact shb2)
    · have hge2' : strstart + look ≤ hw := by simp [Sem.cmpOrd] at hge2; omega
      have hc258 : strstart + look + 258 < 2 ^ 64 := by omega
      have hcur32 : strstart + look < 2 ^ 32 := by omega
      rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      shb_read_fld shb
      rw [vcExprR_binary_mk, vcExprR_cast_mk]
      unfold vcExprR
      fw_reg_simp
      dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
      refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
      refine vcCast_of_pure (fw_cast_ulg_self _) ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.u64.usualArith .i32 = .u64 from rfl]
      refine ⟨fun h => absurd h (by decide), ?_⟩
      rw [fw_add_u64_258 hcur32]
      try unfold vcBinary vcIntBinOp
      try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
      rw [show IntKind.u64.usualArith .u64 = .u64 from rfl, fw_valIntNum_u64 hhw64, fw_valIntNum_u64 hc258]
      refine ⟨trivial, fw_branch_ite (fun hlt3 => ?_) (fun hge3 => ?_)⟩
      · have hlt3' : hw < strstart + look + 258 := by simp [Sem.cmpOrd] at hlt3; omega
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
        unfold vcExprDiscard
        fw_reg_simp
        rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_cast_mk]
        unfold vcExprR
        fw_reg_simp
        dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
        refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
        refine vcCast_of_pure (fw_cast_ulg_self _) ?_
        rw [vcExprR_lit_mk]
        unfold vcBinary vcIntBinOp
        dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
        rw [show IntKind.u64.usualArith .i32 = .u64 from rfl]
        refine ⟨fun h => absurd h (by decide), ?_⟩
        rw [fw_add_u64_258 hcur32]
        shb_read_fld shb
        try unfold vcBinary vcIntBinOp
        try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
        rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
        refine ⟨fun h => absurd h (by decide), ?_⟩
        rw [fw_sub_u64 hc258 (by omega)]
        refine ⟨by simp, rfl, ?_⟩
        refine ⟨by first | trivial | rfl, ?_⟩
        dsimp only [Sem.assignOpToBin?]
        refine vcCast_of_pure (fw_cast_ulg_self _) ?_
        refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
        subst hnv
        refine vcStmtListGen_if_reg_none "init" (winSize - hw < strstart + look + 258 - hw)
          (vt := .int .u64 (BitVec.ofNat 64 (winSize - hw)))
          (vf := .int .u64 (BitVec.ofNat 64 (strstart + look + 258 - hw)))
          (ty := .typedef "ulg" (.int .u64)) rfl ?_ ?_ ?_
        · rw [vcExprR_binary_mk]
          unfold vcExprR
          fw_reg_simp
          dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
          refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
          rw [vcExprR_binary_mk]
          shb_read_fld shb
          shb_read_fld shb
          try unfold vcBinary vcIntBinOp
          try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
          rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
          refine ⟨fun h => absurd h (by decide), ?_⟩
          rw [fw_sub_u64 hws64 hhw]
          try unfold vcBinary vcIntBinOp
          try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
          rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
          refine ⟨trivial, rfl, ?_⟩
          rw [fw_valIntNum_u64 (by omega), fw_valIntNum_u64 (by omega)]
          exact fw_truthy_cmp (by unfold Sem.cmpOrd; simp only [decide_eq_true_eq]; omega)
        · intro _
          rw [vcStmtGen_expr_mk]
          unfold vcExprDiscard
          fw_reg_simp
          rw [vcExprR_binary_mk]
          shb_read_fld shb
          shb_read_fld shb
          try unfold vcBinary vcIntBinOp
          try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
          rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
          refine ⟨fun h => absurd h (by decide), ?_⟩
          rw [fw_sub_u64 hws64 hhw]
          refine ⟨by simp, rfl, ?_⟩
          refine ⟨by first | trivial | rfl, ?_⟩
          dsimp only [Sem.assignOpToBin?]
          refine vcCast_of_pure (fw_cast_ulg_self _) ?_
          refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
          subst hnv
          exact rfl
        · have hite : (if winSize - hw < strstart + look + 258 - hw then Val.int .u64 (BitVec.ofNat 64 (winSize - hw))
              else Val.int .u64 (BitVec.ofNat 64 (strstart + look + 258 - hw))) =
              Val.int .u64 (BitVec.ofNat 64 (min (strstart + look + 258 - hw) (winSize - hw))) := by
            split
            · rw [Nat.min_eq_right (by omega)]
            · rw [Nat.min_eq_left (by omega)]
          rw [hite]
          fw_reg_simp
          have hinit32 : min (strstart + look + 258 - hw) (winSize - hw) < 2 ^ 32 := by omega
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          unfold vcExprDiscard; rw [vcExprR_call_mk]
          refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memset_not_global memset_not_enum
            h.prog_fnProtos_memset ?_
          dsimp only [CTy.unqual]; rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          unfold vcCallArgs
          rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
          shb_read_fld shb
          shb_read_fld shb
          have hhw_nat : (BitVec.ofNat 64 hw).toNat = hw := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhw64]
          have hadd_w := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
            (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := hw)
            hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
          unfold vcBinary Sem.applyBinary
          simp only [CTy.isPtr, CTy.unqual, CTy.decay, isFnCTy, Sem.valAsInt?, IntKind.signed,
            Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
            Option.map]
          erw [hhw_nat]
          rw [hadd_w]
          dsimp only
          unfold vcCallArgs
          rw [vcExprR_lit_mk]
          unfold vcCallArgs
          rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk]
          unfold vcExprR
          fw_reg_simp
          dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
          refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
          refine vcCast_of_pure (fw_cast_u64_u32 hinit32) ?_
          unfold vcCallArgs
          simp only [List.nil_append, List.cons_append]
          have hlen_nat : (BitVec.ofNat 64 (min (strstart + look + 258 - hw) (winSize - hw))).toNat =
              min (strstart + look + 258 - hw) (winSize - hw) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hoff_eq : Int64.ofInt (Int64.toInt 0 + ((hw : Nat) : Int)) = Int64.ofInt ((hw : Nat) : Int) := by
            rw [show Int64.toInt 0 = 0 from rfl, Int.zero_add]
          have hco : Sem.coerceCallArgs m1
              (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).paramTys
              (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).variadic
              [(Val.ptr dw.winBid (Int64.ofInt (Int64.toInt 0 + ((hw : Nat) : Int))),
                  (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
                (Sem.ofIntCast IntKind.i32 0, CTy.int IntKind.i32),
                (Val.int IntKind.u32 (BitVec.ofNat 32 (min (strstart + look + 258 - hw) (winSize - hw))),
                  CTy.int IntKind.u32)] =
              some [.ptr dw.winBid (Int64.ofInt ((hw : Nat) : Int)), .int .i32 0,
                .int .u64 (BitVec.ofNat 64 (min (strstart + look + 258 - hw) (winSize - hw)))] := by
            have hp_ms : (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).paramTys =
              [.ptr .void, .int .i32, .int .u64] := rfl
            have hv_ms : (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).variadic =
              false := rfl
            rw [hp_ms, hv_ms, hoff_eq]
            simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
              BitVec.ofInt_natCast]
            exact congrArg _ (fw_u32_to_u64 hinit32)
          rw [hco]; dsimp only
          have hoff_toInt : (Int64.ofInt ((hw : Nat) : Int)).toInt = ((hw : Nat) : Int) :=
            int64_ofInt_toInt (by omega) (by omega)
          have hwr : Libc.validWritableRange m1 dw.winBid (Int64.ofInt ((hw : Nat) : Int))
              (BitVec.ofNat 64 (min (strstart + look + 258 - hw) (winSize - hw))).toNat = true := by
            rw [hlen_nat, validWritableRange_iff]
            refine ⟨wblk, hwb, hwperm, inBounds_iff.mpr ⟨by rw [hoff_toInt]; omega, ?_⟩⟩
            rw [hoff_toInt, Int.toNat_natCast]; omega
          refine ⟨⟨dw.winBid, _, 0, _, rfl, hwr⟩, ?_⟩
          intro rv_ms m2 os2 hpo_ms
          rcases hpo_ms with ⟨bd', od', c', n', hargs_ms, _, hos_ms, hnext2, hother2, hwr2⟩
          subst os2
          injection hargs_ms with e0 t1; injection e0 with e_bd e_od
          injection t1 with e1 t2; have e_c := eq_of_heq (Val.int.inj e1).2
          injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
          subst bd' od' c' n'
          obtain ⟨wblk2, hwb2, hwa2⟩ := hwr2 wblk hwb
          rw [hlen_nat] at hwa2
          have hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid := hother2 dw.stBid hne
          have shb2 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema vals [] :=
            SymHeap1B.init (shb.sh.sAt.of_blocks_eq hm2_st)
          rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
          shb_write_lhs shb2
          unfold vcExprR
          fw_reg_simp
          dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
          refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
          apply SymHeap1B.vc_assign_compound shb2 "high_water"
            (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
          try unfold vcBinary vcIntBinOp
          try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
          rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
          refine ⟨fun h => absurd h (by decide), ?_⟩
          rw [fw_add_u64 hhw64 (by omega)]
          refine vcCast_of_pure (fw_cast_ulg_self _) ?_
          refine ⟨⟨_, rfl⟩, fun m3 shb3 => ?_⟩
          simp only [symState_exitBlock_mk, fwRegs, List.length, freeStack_nil, List.drop, List.take, List.map,
            Nat.sub_self]
          have hn1 : ¬ hw < strstart + look := by omega
          have hzr : fwZeroRange winSize (strstart + look) hw =
              (hw, min (strstart + look + 258 - hw) (winSize - hw)) := by
            simp only [fwZeroRange, hlt', hn1, hlt3', ↓reduceIte]
          have hhwv : fwHighWater winSize (strstart + look) hw =
              hw + min (strstart + look + 258 - hw) (winSize - hw) := by
            simp only [fwHighWater, hlt', hn1, hlt3', ↓reduceIte]
          exact hk1 hlt' hlt3' m2 m3 wblk2 hnext2 hother2 hwb2 (by rw [hzr]; exact hwa2)
            (by rw [hhwv]; exact shb3)
      · have hge3' : strstart + look + 258 ≤ hw := by simp [Sem.cmpOrd] at hge3; omega
        simp only [symState_exitBlock_mk, fwRegs, List.length, freeStack_nil, List.drop, List.take, List.map,
          Nat.sub_self]
        refine hk0 ?_
        have hn1 : ¬ hw < strstart + look := by omega
        have hn2 : ¬ hw < strstart + look + 258 := by omega
        simp only [fwHighWater, hlt', hn1, hn2, ↓reduceIte]
  · have hge' : winSize ≤ hw := by simp [Sem.cmpOrd] at hge; omega
    refine hk0 ?_
    have hn0 : ¬ hw < winSize := by omega
    simp only [fwHighWater, hn0, ↓reduceIte]

end Zlib.Proof
