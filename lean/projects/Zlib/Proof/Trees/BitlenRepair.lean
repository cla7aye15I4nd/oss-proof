import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup

/-!
# Overflow Kraft-Repair & Depth-Reassignment Passes of `gen_bitlen` (`Zlib.Proof.TreesBitlenRepair`)

Proves Loops 2, 3, 4, and 5 of `gen_bitlen` (the overflow Kraft-repair `do-while` pass and
the leaf depth-reassignment pass with exact `opt_len` adjustment). Every theorem is `≤ 250` LOC.
-/

namespace Zlib.Proof.TreesBitlenRepair

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup

set_option maxRecDepth 4096

/-! ## 1. Pure & Structural Helpers for `gen_bitlen` Loops 2–5 -/

theorem repairStep_repairIter (L : Nat) : ∀ k (c : Nat → Nat),
    repairStep L (repairIter L k c) = repairIter L (k + 1) c
  | 0, _ => rfl
  | k + 1, c => repairStep_repairIter L k (repairStep L c)

theorem bv64_optLen_adjust_bv (acc : BitVec 64) (f oldL newL xb : Nat) :
    acc + BitVec.ofNat 64 f * BitVec.ofNat 64 (oldL + xb) +
      (BitVec.ofNat 64 newL - BitVec.ofNat 64 oldL) * BitVec.ofNat 64 f =
    acc + BitVec.ofNat 64 f * BitVec.ofNat 64 (newL + xb) := by
  rw [BitVec.ofNat_add oldL xb, BitVec.ofNat_add newL xb,
    BitVec.mul_comm (BitVec.ofNat 64 newL - BitVec.ofNat 64 oldL),
    BitVec.add_assoc, ← BitVec.mul_add]
  congr 2; bv_omega

theorem bv64_ofInt_valIntNum (x : BitVec 64) :
    BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 ↑x.toNat).toNat = x.toNat
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem bv32_cast_bv {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits z)) =
      BitVec.ofInt IntKind.i32.bits z :=
  congrArg (BitVec.ofInt IntKind.i32.bits) (bv32_valIntNum h1 h2)

theorem u16_valIntNum {n : Nat} (hn : n < 65536) :
    valIntNum .u16 (BitVec.ofNat 16 n) = (n : Int) := by
  unfold valIntNum
  simp only [intKind_signed_u16, Bool.false_eq_true, ↓reduceIte]
  exact congrArg Int.ofNat (bv16_tn_ofNat hn)

theorem u16_idx {n : Nat} (hn : n < 65536) :
    (if IntKind.u16.signed then (BitVec.ofNat 16 n).toInt else ((BitVec.ofNat 16 n).toNat : Int)) = (n : Int) :=
  u16_valIntNum hn

theorem u16_to_i32_cast_eq {n : Nat} (hn : n < 65536) :
    Val.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u16 (BitVec.ofNat 16 n))) =
      Val.int .i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) :=
  congrArg (fun x => Val.int .i32 (BitVec.ofInt IntKind.i32.bits x)) (u16_valIntNum hn)

theorem u16_to_u16_cast_eq {n : Nat} (hn : n < 65536) :
    Val.int .u16 (BitVec.ofInt IntKind.u16.bits (valIntNum .u16 (BitVec.ofNat 16 n))) =
      Val.int .u16 (BitVec.ofNat 16 n) := by
  rw [u16_valIntNum hn]; exact congrArg (Val.int .u16) (bv16_ofInt_natCast n)

theorem u16_to_u64_bv {n : Nat} (hn : n < 65536) :
    BitVec.ofInt 64 (valIntNum .u16 (BitVec.ofNat 16 n)) = BitVec.ofNat 64 n := by
  rw [u16_valIntNum hn]; exact bv64_ofInt_natCast n

theorem vcBranch_i32 {v : BV32} {P Q : Prop} :
    vcBranch (.int .i32 v) P Q = ((v ≠ 0 → P) ∧ (¬ v ≠ 0 → Q)) := rfl

theorem castVal_ush_of_i32 {n : Nat} (m : Mem) (hn : n < 65536) :
    Sem.castVal m (.typedef "ush" (.int .u16))
      (.int .u16 (BitVec.ofInt IntKind.u16.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))))) =
      some (.int .u16 (BitVec.ofNat 16 n)) := by
  rw [bv32_valIntNum (by omega) (by omega)]
  unfold Sem.castVal Sem.ofIntCast
  dsimp only [CTy.isVoid, CTy.unqual, CTy.intKind?]
  simp only [intKind_signed_u16, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (some ∘ Val.int .u16)
  change BitVec.ofInt 16 ↑(BitVec.ofInt 16 (n : Int)).toNat = BitVec.ofNat 16 n
  rw [bv16_ofInt_natCast, bv16_ofInt_natCast, bv16_tn_ofNat hn]

def genBitlenStmts (prog : Prog) : List AnnStmt :=
  match genBitlenAnn prog with
  | .block ss => ss
  | _ => []

abbrev GenBitlenPass3Mod (tk : TreeKind) (maxCode : Nat) (off : Nat) : Prop :=
  (∃ i < tk.treeCap, i ≤ maxCode ∧ tk.treeOff + 4 * i + 2 ≤ off ∧ off < tk.treeOff + 4 * i + 4) ∨
  (5912 ≤ off ∧ off < 5920)

/-! ## 2. Loop 5 (`while (n != 0)`) Modular Proof -/

/-- Leaf length-update `if ((unsigned)tree[m].Len != (unsigned)bits)` inside Loop 5. -/
private theorem genBitlen_loop5_update_if_vc {prog : Prog} {gEnv : Env} {m0 m5 : Mem} {os0 osE : OSState}
    {contracts : ContractEnv} {baseEnv : Env} {kIf : ContPost}
    {stBid ebBid : BlockId} {sblk5_0 sblk5 : Block} {tk : TreeKind}
    {maxCode bitsVal h' nVal mNode : Nat} {freq5 lenCur : Nat → Nat} {optBase : BitVec 64}
    {stVal r_xb r_f : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (_hmc_lt : maxCode < tk.elems)
    (hb1 : 1 ≤ bitsVal) (hbL : bitsVal ≤ tk.maxLen)
    (hh'_lt : h' < HEAP_SIZE) (hn_le : nVal ≤ maxCode + 1)
    (hm_le : mNode ≤ maxCode) (hmNode_cap : mNode < tk.treeCap)
    (hsb5_0 : m5.blocks stBid = some sblk5 → True)
    (hsb50_blk : Mem) (hsb5_init : hsb50_blk.blocks stBid = some sblk5_0)
    (hbm5 : BlkMut hsb50_blk m5 stBid (GenBitlenPass3Mod tk maxCode))
    (hsb5 : m5.blocks stBid = some sblk5) (hsrw5 : sblk5.perm = .rw)
    (hssz5 : 5968 ≤ sblk5.size) (hsba5 : sblk5.baseAddr.toNat % 8 = 0)
    (hold_1 : 1 ≤ lenCur mNode) (hold_L : lenCur mNode ≤ tk.maxLen)
    (hlenCur_m : Sem.readVal prog.tags m5 stBid (Int64.ofNat (tk.treeOff + 4 * mNode + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (lenCur mNode))))
    (hfreq5_0 : freq5 mNode < 65536 ∧
      Sem.readVal prog.tags hsb50_blk stBid (Int64.ofNat (tk.treeOff + 4 * mNode)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq5 mNode))))
    (hopt_cur5 : Sem.readVal prog.tags m5 stBid 5912 (.int .u64) =
      some (.int .u64 (optBase + rs64 (fun i =>
        if 1 ≤ lenCur i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hafter_if : ∀ (m6 : Mem),
      BlkMut m5 m6 stBid (GenBitlenPass3Mod tk maxCode) →
      Sem.readVal prog.tags m6 stBid (Int64.ofNat (tk.treeOff + 4 * mNode + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 bitsVal)) →
      (∀ i < tk.treeCap, i ≠ mNode →
        Sem.readVal prog.tags m6 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          Sem.readVal prog.tags m5 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16)) →
      Sem.readVal prog.tags m6 stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          let lenNew := fun x => if x = mNode then bitsVal else lenCur x
          if 1 ≤ lenNew i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenNew i + tk.extraFn i) else 0#64)
          (maxCode + 1))) →
      kIf.normal {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits h'))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nVal))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits mNode))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xb r_f (.int .i32 0),
        stack := [], mem := m6, os := osE }) :
    match annStmtAt (genBitlenStmts prog) 17 with
    | .forLoop _ _ _ (.block [_, .whileLoop _ (.block [_, _, ifUpdStmt, _]) _ _]) _ _ =>
      vcStmtGen true prog zlibPointerConfig contracts baseEnv .void kIf
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits h'))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits nVal))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits mNode))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xb r_f (.int .i32 0),
          stack := [], mem := m5, os := osE }
        ifUpdStmt
    | _ => True := by
  have _ := hsb5_0; have _ := hh'_lt; have _ := hn_le
  have htk_b := tk.bounds
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  let lenNew : Nat → Nat := fun x => if x = mNode then bitsVal else lenCur x
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk]
  refine TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsb5 (by omega) (by omega)
    (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    hlenCur_m ?_
  refine vcCast_int_pure rfl ?_
  rw [vcExprR_cast_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcCast_int_pure rfl ?_
  refine vcBin_u32_cmp (a := lenCur mNode) (b := bitsVal) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (u16_to_u32_valIntNum (by omega))
    (i32_to_u32_valIntNum (by omega))
    (by omega) (by omega) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hne_len : lenCur mNode ≠ bitsVal
  · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hfreq5_m : freq5 mNode < 65536 ∧
        Sem.readVal prog.tags m5 stBid (Int64.ofNat (tk.treeOff + 4 * mNode)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq5 mNode))) :=
      ⟨hfreq5_0.1, (hbm5.readVal_nat_unchanged hsb5_init (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hfreq5_0.2⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_stField_addSub_u64
      (delta := (BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode)) * BitVec.ofNat 64 (freq5 mNode))
      h.prog_tags_eq (Or.inl ⟨rfl, rfl⟩) rfl hsb5 hsrw5 hssz5 hsba5
      fd_opt_len rfl rfl (by decide) (by decide) hopt_cur5 ?_ ?_
    · rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcCast_int_pure rfl ?_
      refine TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsb5 (by omega) (by omega)
        (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        hlenCur_m ?_
      refine vcBin_u64_arith (v1 := BitVec.ofNat 64 bitsVal) (v2 := BitVec.ofNat 64 (lenCur mNode))
        (res := BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode))
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl
        (i32_to_u64_bv (by omega))
        (u16_to_u64_bv (by omega)) ?_
      refine TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsb5 (by omega) (by omega)
        (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        hfreq5_m.2 ?_
      refine vcBin_u64_arith
        (v1 := BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode))
        (v2 := BitVec.ofNat 64 (freq5 mNode))
        (res := (BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode)) * BitVec.ofNat 64 (freq5 mNode))
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl rfl rfl
        (bv64_ofInt_valIntNum _)
        (u16_to_u64_bv hfreq5_m.1)
        ⟨rfl, rfl, rfl, rfl, .u64, _, rfl, rfl, bv64_ofInt_valIntNum _⟩
    intro m5a hbm_opt hrd_opt
    dsimp only
    obtain ⟨sblk5a, hsb5a, hmeta5a, _⟩ := hbm_opt.blkRel sblk5 hsb5
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_ctData_write_eq h.prog_tags_eq rfl hsz_ct hsb5a
      (hmeta5a.permEq.symm.trans hsrw5) (by rw [hmeta5a.baseAddrEq]; omega) htk_b.2.2.2.1
      (by rw [hmeta5a.sizeEq]; omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by
        rw [vcExprR_cast_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        exact vcCast_int_pure rfl ⟨rfl, rfl, rfl, castVal_ush_of_i32 _ (by omega)⟩) ?_
    intro m6 hbm_len hrd_len
    dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.take_zero, List.map_nil, freeStack_nil]
    have hbm56 : BlkMut m5 m6 stBid (GenBitlenPass3Mod tk maxCode) :=
      (hbm_opt.trans hbm_len).mono (fun off hoff => by
        rcases hoff with h1 | h2
        · exact Or.inr h1
        · exact Or.inl ⟨mNode, hmNode_cap, hm_le, h2⟩)
    have hrs_adj : optBase + rs64 (fun i =>
          if 1 ≤ lenCur i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
          (maxCode + 1) +
        (BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode)) * BitVec.ofNat 64 (freq5 mNode) =
        optBase + rs64 (fun i =>
          if 1 ≤ lenNew i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenNew i + tk.extraFn i) else 0#64)
          (maxCode + 1) := by
      have hupd := rs64_update_add (n := maxCode + 1) (k := mNode)
        (F := fun i => if 1 ≤ lenCur i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
        (G := fun i => if 1 ≤ lenNew i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenNew i + tk.extraFn i) else 0#64)
        (d := (BitVec.ofNat 64 bitsVal - BitVec.ofNat 64 (lenCur mNode)) * BitVec.ofNat 64 (freq5 mNode))
        (by omega) (fun i _ => by
          by_cases e : i = mNode
          · subst i; simp only [lenNew, ↓reduceIte, hb1, hold_1]
            have hadj := bv64_optLen_adjust_bv 0#64 (freq5 mNode) (lenCur mNode) bitsVal (tk.extraFn mNode)
            simpa only [BitVec.zero_add] using hadj.symm
          · simp [lenNew, e])
      rw [hupd, BitVec.add_assoc]
    refine hafter_if m6 hbm56 hrd_len (fun i hi hne => ?_) ?_
    · exact (hbm_len.readVal_nat_unchanged hsb5a (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans
        (hbm_opt.readVal_nat_unchanged hsb5 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega))
    · rw [← hrs_adj]
      exact (hbm_len.readVal_nat_unchanged (off := 5912) hsb5a (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hrd_opt
  · rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have heq_len : lenCur mNode = bitsVal := Classical.not_not.mp hne_len
    have hlenNew_eq : lenNew = lenCur := funext fun x => by
      dsimp only [lenNew]; split
      · rename_i hx; subst hx; exact heq_len.symm
      · rfl
    refine hafter_if m5 ((BlkMut.refl m5 stBid).mono (fun _ hc => False.elim hc))
      (by rw [← heq_len]; exact hlenCur_m)
      (fun _ _ _ => rfl)
      (by change _ = some (Val.int .u64 (optBase + rs64 (fun i =>
            if 1 ≤ lenNew i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenNew i + tk.extraFn i) else 0#64) (maxCode + 1)))
          rw [hlenNew_eq]; exact hopt_cur5)

/-- Body of Loop 5 (`while (n != 0)`) when `nVal ≠ 0`. -/
private theorem genBitlen_loop5_body_vc {prog : Prog} {gEnv : Env} {m0 mE0 m5 : Mem} {os0 osE : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk5_0 sblk5 : Block} {tk : TreeKind}
    {hm J maxCode bitsVal h0 h0_5 hVal nVal : Nat}
    {H5 freq5 blFinal blFinal5 len0_5 lenCur : Nat → Nat} {optBase : BitVec 64}
    {stVal r_m0 r_m0_5 r_m r_xbits0 r_xb r_f0 r_f : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hb1 : 1 ≤ bitsVal) (hbL : bitsVal ≤ tk.maxLen)
    (_hh5_1 : hm + 1 ≤ hVal) (hh5_2 : hVal ≤ HEAP_SIZE)
    (hnz : nVal ≠ 0) (hn_le_bl : nVal ≤ blFinal5 bitsVal)
    (hbl_b_le : blFinal5 bitsVal ≤ maxCode + 1)
    (hS5 : PShape H5 hm J tk.elems maxCode)
    (hsb5_0 : mE0.blocks stBid = some sblk5_0) (hsrw5_0 : sblk5_0.perm = .rw)
    (hssz5_0 : 5968 ≤ sblk5_0.size) (hsba5_0 : sblk5_0.baseAddr.toNat % 8 = 0)
    (hr0_5 : genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits h0))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal bitsVal))) r_m0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits0 r_f0 (.int .i32 0) =
      genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits h0_5))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal5 bitsVal))) r_m0_5
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xb r_f (.int .i32 0))
    (hhm5_0 : Sem.readVal prog.tags mE0 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hbl5_0 : ∀ b ≤ 15, blFinal5 b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags mE0 stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal5 b))))
    (hlen0_5_rd : ∀ i ≤ maxCode, len0_5 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags mE0 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len0_5 i))))
    (hopt0_5_rd : Sem.readVal prog.tags mE0 stBid 5912 (.int .u64) =
      some (.int .u64 (optBase + rs64 (fun i =>
        if 1 ≤ len0_5 i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (len0_5 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hpref5 : nLeavesPrefix H5 hm maxCode hVal = rs blFinal5 bitsVal + nVal)
    (hH5_0 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mE0 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H5 q))))
    (hfreq5_0 : ∀ i ≤ maxCode, freq5 i < 65536 ∧
      Sem.readVal prog.tags mE0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq5 i))))
    (hbm5 : BlkMut mE0 m5 stBid (GenBitlenPass3Mod tk maxCode))
    (hsb5 : m5.blocks stBid = some sblk5) (hsrw5 : sblk5.perm = .rw)
    (hssz5 : 5968 ≤ sblk5.size) (hsba5 : sblk5.baseAddr.toNat % 8 = 0)
    (hlenCur_rd : ∀ i ≤ maxCode, lenCur i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenCur i))))
    (hlenCur_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H5 q = i) ↔ 1 ≤ lenCur i)
    (hdl5_rd : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hge_bits : ∀ q, hVal ≤ q → q < HEAP_SIZE → H5 q ≤ maxCode → bitsVal ≤ lenCur (H5 q))
    (hcnt_above5 : ∀ b, bitsVal < b → b ≤ tk.maxLen →
      rs (fun q => if hVal ≤ q ∧ H5 q ≤ maxCode ∧ lenCur (H5 q) = b then 1 else 0) HEAP_SIZE = blFinal5 b)
    (hcnt_eq5 : rs (fun q => if hVal ≤ q ∧ H5 q ≤ maxCode ∧ lenCur (H5 q) = bitsVal then 1 else 0) HEAP_SIZE =
      blFinal5 bitsVal - nVal)
    (hmono5 : ∀ q1 q2, hVal ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H5 q1 ≤ maxCode → H5 q2 ≤ maxCode →
      lenCur (H5 q1) ≤ lenCur (H5 q2))
    (hopt_cur5 : Sem.readVal prog.tags m5 stBid 5912 (.int .u64) =
      some (.int .u64 (optBase + rs64 (fun i =>
        if 1 ≤ lenCur i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
        (maxCode + 1)))) :
    match annStmtAt (genBitlenStmts prog) 17 with
    | .forLoop _ _ _ (.block [_, .whileLoop _ body5 inv5 meas5]) _ _ =>
      ∀ (kAfter5 : ContPost) (og : String → SymState → Prop),
      let s0_5 : SymState := {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits h0))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal bitsVal))) r_m0
          (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits0 r_f0 (.int .i32 0),
        stack := [], mem := mE0, os := osE }
      let postIter := fun s'' : SymState =>
        if true then meas5 s'' < hVal ∧ inv5 s0_5 (meas5 s'') s'' else inv5 s0_5 0 s''
      vcStmtGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postIter, onBreak := kAfter5.normal, onContinue := postIter,
          onReturn := kAfter5.onReturn, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits nVal)) r_m
            (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xb r_f (.int .i32 0),
          stack := [], mem := m5, os := osE }
        body5
    | _ => True := by
  have htk_b := tk.bounds
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc5_lt := hS5.maxc_lt
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  have hpos_pref : 0 < nLeavesPrefix H5 hm maxCode hVal := by omega
  have hh_gt : hm + 1 < hVal := nLeavesPrefix_pos_lt hpos_pref
  let h' : Nat := hVal - 1
  have hh'_1 : hm + 1 ≤ h' := by omega
  have hh'_lt : h' < HEAP_SIZE := by omega
  let mNode : Nat := H5 h'
  have hmNode_cap : mNode < tk.treeCap := hS5.lt_treeCap (by omega) hh'_lt
  have hH5_cur : Sem.readVal prog.tags m5 stBid (Int64.ofNat (3008 + 4 * h')) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits mNode)) :=
    (hbm5.readVal_nat_unchanged hsb5_0 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
      (hH5_0 h' (by omega) hh'_lt)
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  intro kAfter5 og
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq_mut rfl rfl ?_
  refine vcExprR_arr_elem_mut (baseOff := 3008) (el := .int .i32) (elemSz := 4) (idx := h')
    (fun _ _ hc => by cases hc) hsz_i32 (by decide) (by decide) hsb5 (by omega) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsb5 fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var_incDec_i32 (op := .preDec) (x := "h") (a := hVal) (a' := (h' : Nat))
      rfl (by dsimp only; omega) (by omega) (by omega)
      ⟨rfl, rfl, ⟨.i32, _, rfl, bv32_idx (by dsimp only; omega) (by dsimp only; omega)⟩, by decide, rfl,
        vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩⟩)
    hH5_cur
  dsimp only
  rw [bv32_cast_bv (by omega) (by omega)]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcBin_i32_cmp (a := mNode) (b := maxCode) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
    (by omega) (by omega) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hm_gt : maxCode < mNode
  · rw [cmpOrd_gt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_continueStmt_mk]
    dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.take_zero, List.map_nil, freeStack_nil]
    have hpref' : nLeavesPrefix H5 hm maxCode h' = rs blFinal5 bitsVal + nVal := by
      have hst := nLeavesPrefix_step (H := H5) (hm := hm) (maxc := maxCode) hh_gt
      rw [ite_eq_right (show ¬ H5 h' ≤ maxCode by omega), Nat.add_zero] at hst
      exact hst.symm.trans hpref5
    refine ⟨by rw [show (gbLoop5Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (h' : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
      stBid, ebBid, sblk5_0, tk, hm, J, maxCode, bitsVal, h0_5, h', nVal,
      H5, freq5, blFinal5, len0_5, lenCur, optBase, stVal, r_m0_5,
      .int .i32 (BitVec.ofInt IntKind.i32.bits mNode), r_xb, r_f,
      rfl, rfl, rfl, hsb5_0, hsrw5_0, hssz5_0, hsba5_0, hr0_5, rfl,
      hb1, hbL, hh'_1, by omega, hn_le_bl,
      by rw [show (gbLoop5Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (h' : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      hS5, hhm5_0, hbl5_0, hlen0_5_rd, hopt0_5_rd, hpref', hH5_0, hfreq5_0,
      hbm5, hlenCur_rd, hlenCur_iff, hdl5_rd,
      fun q hq1 hq2 hle => by
        by_cases e : q = h'
        · subst e; omega
        · exact hge_bits q (by omega) hq2 hle,
      fun b hb_gt hb_le => by
        rw [← hcnt_above5 b hb_gt hb_le]; apply rs_congr; intro q hq
        by_cases e : q = h'
        · subst e; rw [ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega)]
        · by_cases hge : hVal ≤ q
          · have hge' : h' ≤ q := by omega
            simp only [hge, hge', true_and]
          · have hnge' : ¬ h' ≤ q := by omega
            simp only [hge, hnge', false_and, ↓reduceIte],
      ?_, fun q1 q2 h1 h12 h2 hle1 hle2 => by
        have hge1 : hVal ≤ q1 := by
          by_cases e : q1 = h'
          · subst e; omega
          · omega
        exact hmono5 q1 q2 hge1 h12 h2 hle1 hle2,
      hopt_cur5⟩
    rw [← hcnt_eq5]; apply rs_congr; intro q hq
    by_cases e : q = h'
    · subst e; rw [ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega)]
    · by_cases hge : hVal ≤ q
      · have hge' : h' ≤ q := by omega
        simp only [hge, hge', true_and]
      · have hnge' : ¬ h' ≤ q := by omega
        simp only [hge, hnge', false_and, ↓reduceIte]
  · rw [cmpOrd_gt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hm_le : mNode ≤ maxCode := by omega
    have hold_1 : 1 ≤ lenCur mNode := (hlenCur_iff mNode hm_le).mp ⟨h', by omega, hh'_lt, rfl⟩
    have hold_L : lenCur mNode ≤ tk.maxLen := (hlenCur_rd mNode hm_le).1
    have hpref' : nLeavesPrefix H5 hm maxCode h' = rs blFinal5 bitsVal + (nVal - 1) := by
      have hst := nLeavesPrefix_step (H := H5) (hm := hm) (maxc := maxCode) hh_gt
      have hm_le' : H5 (hVal - 1) ≤ maxCode := hm_le
      rw [ite_eq_left hm_le'] at hst
      change nLeavesPrefix H5 hm maxCode (hVal - 1) = _
      omega
    let lenNew : Nat → Nat := fun x => if x = mNode then bitsVal else lenCur x
    rw [vcStmtListGen_cons_mk]
    refine genBitlen_loop5_update_if_vc h hmc5_lt hb1 hbL hh'_lt (by omega) hm_le hmNode_cap
      (fun _ => trivial) mE0 hsb5_0 hbm5 hsb5 hsrw5 hssz5 hsba5 hold_1 hold_L
      (hlenCur_rd mNode hm_le).2 (hfreq5_0 mNode hm_le) hopt_cur5 ?_
    intro m6 hbm56 hrd_m6 hun_m6 hopt_m6
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcD_var_incDec_i32 (op := .postDec) (a := nVal) (a' := (nVal - 1 : Nat))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.take_zero, List.map_nil, freeStack_nil]
    have hne_above : ∀ q, hVal ≤ q → q < HEAP_SIZE → H5 q ≠ mNode := fun q hq1 hq2 heq => by
      have := hS5.inj q h' (by omega) hq2 (by omega) hh'_lt heq; omega
    have hlenNew_above : ∀ q, hVal ≤ q → q < HEAP_SIZE → lenNew (H5 q) = lenCur (H5 q) :=
      fun q hq1 hq2 => ite_eq_right (hne_above q hq1 hq2)
    refine ⟨by rw [show (gbLoop5Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (h' : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
      stBid, ebBid, sblk5_0, tk, hm, J, maxCode, bitsVal, h0_5, h', nVal - 1,
      H5, freq5, blFinal5, len0_5, lenNew, optBase, stVal, r_m0_5,
      .int .i32 (BitVec.ofInt IntKind.i32.bits mNode), r_xb, r_f,
      rfl, rfl, rfl, hsb5_0, hsrw5_0, hssz5_0, hsba5_0, hr0_5, rfl,
      hb1, hbL, hh'_1, by omega, by omega,
      by rw [show (gbLoop5Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (h' : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      hS5, hhm5_0, hbl5_0, hlen0_5_rd, hopt0_5_rd, hpref', hH5_0, hfreq5_0,
      (hbm5.trans hbm56).mono (fun _ hoff => hoff.elim id id),
      fun i hi => by
        by_cases e : i = mNode
        · subst e; simp only [lenNew, ↓reduceIte]; exact ⟨hbL, hrd_m6⟩
        · simp only [lenNew, e, ↓reduceIte]
          exact ⟨(hlenCur_rd i hi).1, (hun_m6 i (by omega) e).trans (hlenCur_rd i hi).2⟩,
      fun i hi => by
        by_cases e : i = mNode
        · subst e; simp only [lenNew, ↓reduceIte]
          exact ⟨fun _ => hb1, fun _ => ⟨h', by omega, hh'_lt, rfl⟩⟩
        · simp only [lenNew, e, ↓reduceIte]; exact hlenCur_iff i hi,
      fun i hi => by
        by_cases e : i = mNode
        · subst e; exact ⟨_, hrd_m6⟩
        · obtain ⟨dl, hdl⟩ := hdl5_rd i hi; exact ⟨dl, (hun_m6 i hi e).trans hdl⟩,
      fun q hq1 hq2 hle => by
        by_cases e : q = h'
        · subst e; simp [lenNew, mNode]
        · rw [hlenNew_above q (by omega) hq2]; exact hge_bits q (by omega) hq2 hle,
      fun b hb_gt hb_le => by
        rw [← hcnt_above5 b hb_gt hb_le]; apply rs_congr; intro q hq
        by_cases e : q = h'
        · subst e; simp only [lenNew, mNode, ↓reduceIte]
          rw [ite_eq_right (fun hc => by omega), ite_eq_right (fun hc => by omega)]
        · by_cases hge : hVal ≤ q
          · have hge' : h' ≤ q := by omega
            rw [hlenNew_above q hge hq]; simp only [hge, hge', true_and]
          · have hnge' : ¬ h' ≤ q := by omega
            simp only [hge, hnge', false_and, ↓reduceIte],
      ?_, fun q1 q2 h1 h12 h2 hle1 hle2 => by
        by_cases e1 : q1 = h'
        · subst e1
          rw [show lenNew (H5 h') = bitsVal from ite_eq_left rfl, hlenNew_above q2 (by omega) h2]
          exact hge_bits q2 (by omega) h2 hle2
        · rw [hlenNew_above q1 (by omega) (by omega), hlenNew_above q2 (by omega) h2]
          exact hmono5 q1 q2 (by omega) h12 h2 hle1 hle2,
      hopt_m6⟩
    have hsplit1 : rs (fun q => if h' ≤ q ∧ H5 q ≤ maxCode ∧ lenNew (H5 q) = bitsVal then 1 else 0) HEAP_SIZE =
        rs (fun q => if hVal ≤ q ∧ H5 q ≤ maxCode ∧ lenCur (H5 q) = bitsVal then 1 else 0) HEAP_SIZE +
        rs (fun q => if q = h' then 1 else 0) HEAP_SIZE := by
      rw [← rs_add]; apply rs_congr; intro q hq
      by_cases e : q = h'
      · subst e; simp only [lenNew, mNode, ↓reduceIte, Nat.le_refl, hm_le, true_and]
        rw [ite_eq_right (fun hc => by omega), Nat.zero_add]
      · rw [ite_eq_right e, Nat.add_zero]
        by_cases hge : hVal ≤ q
        · have hge' : h' ≤ q := by omega
          rw [hlenNew_above q hge hq]; simp only [hge, hge', true_and]
        · have hnge' : ¬ h' ≤ q := by omega
          simp only [hge, hnge', false_and, ↓reduceIte]
    rw [hsplit1, hcnt_eq5, rs_single (fun _ => 1) h' HEAP_SIZE, ite_eq_left hh'_lt]; omega

/-- Modular step lemma for Loop 5 (`while (n != 0)`) inside Loop 4. -/
private theorem genBitlen_loop5_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {kAfter5 : ContPost} {sEntry5 : SymState}
    {stBid ebBid : BlockId} {sblk4 : Block} {tk : TreeKind}
    {hm J maxCode bitsVal h0 : Nat} {H freq blFinal len0 lenCur0 : Nat → Nat} {optBase : BitVec 64}
    {stVal r_m0 r_xbits0 r_f0 : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsEntry : sEntry5 = {
      regs := genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits h0))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal bitsVal))) r_m0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbits0 r_f0 (.int .i32 0),
      stack := [], mem := sEntry5.mem, os := sEntry5.os })
    (hsb4 : sEntry5.mem.blocks stBid = some sblk4) (hsrw4 : sblk4.perm = .rw)
    (hssz4 : 5968 ≤ sblk4.size) (hsba4 : sblk4.baseAddr.toNat % 8 = 0)
    (hb1 : 1 ≤ bitsVal) (hbL : bitsVal ≤ tk.maxLen)
    (hh0_1 : hm + 1 ≤ h0) (hh0_2 : h0 ≤ HEAP_SIZE)
    (hS : PShape H hm J tk.elems maxCode)
    (hhm4 : Sem.readVal prog.tags sEntry5.mem stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hbl4 : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags sEntry5.mem stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal b))))
    (hlen0_4 : ∀ i ≤ maxCode, len0 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags sEntry5.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len0 i))))
    (hopt0_4 : Sem.readVal prog.tags sEntry5.mem stBid 5912 (.int .u64) =
      some (.int .u64 (optBase + rs64 (fun i =>
        if 1 ≤ len0 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len0 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hpref0 : nLeavesPrefix H hm maxCode h0 = rs blFinal bitsVal + blFinal bitsVal)
    (hH4 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags sEntry5.mem stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq4 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags sEntry5.mem stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hlenCur0_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur0 i)
    (hdl0_4 : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags sEntry5.mem stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hlen0_eq : lenCur0 = len0)
    (hgt0 : ∀ q, h0 ≤ q → q < HEAP_SIZE → H q ≤ maxCode → bitsVal < lenCur0 (H q))
    (hcnt_above0 : ∀ b, bitsVal < b → b ≤ tk.maxLen →
      rs (fun q => if h0 ≤ q ∧ H q ≤ maxCode ∧ lenCur0 (H q) = b then 1 else 0) HEAP_SIZE = blFinal b)
    (hmono0 : ∀ q1 q2, h0 ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H q1 ≤ maxCode → H q2 ≤ maxCode →
      lenCur0 (H q1) ≤ lenCur0 (H q2))
    (hexit : ∀ (mEnd : Mem) (hEnd : Nat) (lenEnd : Nat → Nat) (r_mEnd r_xbEnd r_fEnd : Val),
      hm + 1 ≤ hEnd → hEnd ≤ HEAP_SIZE →
      nLeavesPrefix H hm maxCode hEnd = rs blFinal bitsVal →
      BlkMut sEntry5.mem mEnd stBid (GenBitlenPass3Mod tk maxCode) →
      (∀ i ≤ maxCode, lenEnd i ≤ tk.maxLen ∧
        Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenEnd i)))) →
      (∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenEnd i) →
      (∀ i < tk.treeCap, ∃ dl : BitVec 16,
        Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) →
      (∀ q, hEnd ≤ q → q < HEAP_SIZE → H q ≤ maxCode → bitsVal ≤ lenEnd (H q)) →
      (∀ b, bitsVal < b → b ≤ tk.maxLen →
        rs (fun q => if hEnd ≤ q ∧ H q ≤ maxCode ∧ lenEnd (H q) = b then 1 else 0) HEAP_SIZE = blFinal b) →
      rs (fun q => if hEnd ≤ q ∧ H q ≤ maxCode ∧ lenEnd (H q) = bitsVal then 1 else 0) HEAP_SIZE = blFinal bitsVal →
      (∀ q1 q2, hEnd ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H q1 ≤ maxCode → H q2 ≤ maxCode →
        lenEnd (H q1) ≤ lenEnd (H q2)) →
      Sem.readVal prog.tags mEnd stBid 5912 (.int .u64) =
        some (.int .u64 (optBase + rs64 (fun i =>
          if 1 ≤ lenEnd i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenEnd i + tk.extraFn i) else 0#64)
          (maxCode + 1))) →
      kAfter5.normal {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits hEnd))
          (.int .i32 0) r_mEnd
          (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xbEnd r_fEnd (.int .i32 0),
        stack := [], mem := mEnd, os := sEntry5.os }) :
    match annStmtAt (genBitlenStmts prog) 17 with
    | .forLoop _ _ _ (.block [_, while5Stmt]) _ _ =>
      vcStmtGen true prog zlibPointerConfig contracts baseEnv .void kAfter5 sEntry5 while5Stmt
    | _ => True := by
  have htk_b := tk.bounds
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc_lt := hS.maxc_lt
  rcases sEntry5 with ⟨rE, stkE, mE0, osE⟩
  dsimp only at hsEntry hsb4 hhm4 hbl4 hlen0_4 hopt0_4 hH4 hfreq4 hdl0_4 hexit
  injection hsEntry with hrE hstkE _ _; subst hrE hstkE
  subst lenCur0
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  rw [vcStmtGen_whileLoop_mk]
  constructor
  · refine ⟨stBid, ebBid, sblk4, tk, hm, J, maxCode, bitsVal, h0, h0, blFinal bitsVal,
      H, freq, blFinal, len0, len0, optBase, stVal, r_m0, r_m0, r_xbits0, r_f0,
      rfl, rfl, rfl, hsb4, hsrw4, hssz4, hsba4, rfl, rfl, hb1, hbL, hh0_1, hh0_2, Nat.le_refl _,
      by rw [show (gbLoop5Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (h0 : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      hS, hhm4, hbl4, hlen0_4, hopt0_4, hpref0, hH4, hfreq4,
      (BlkMut.refl mE0 stBid).mono (fun _ hc => False.elim hc),
      hlen0_4, hlenCur0_iff, hdl0_4,
      fun q hq1 hq2 hle => Nat.le_of_lt (hgt0 q hq1 hq2 hle),
      hcnt_above0, ?_, hmono0, hopt0_4⟩
    rw [Nat.sub_self]
    refine rs_eq_zero (fun q hq => ite_eq_right (fun ⟨hq1, hq2, hq3⟩ => ?_))
    have := hgt0 q hq1 hq hq2; omega
  · rintro n5 s5 ⟨stBid5, ebBid5, sblk5_0, tk5, hm5, J5, maxCode5, bits5, h0_5, hVal, nVal,
      H5, freq5, blFinal5, len0_5, lenCur, optBase5, stVal5, r_m0_5, r_m, r_xb, r_f,
      hstk5, _, hos5, hsb5_0, hsrw5_0, hssz5_0, hsba5_0, hr0_5, hr1_5,
      hb5_1, hb5_L, hh5_1, hh5_2, hn_le_bl, hn5_eq,
      hS5, hhm5_0, hbl5_0, hlen0_5_rd, hopt0_5_rd, hpref5, hH5_0, hfreq5_0,
      hbm5, hlenCur_rd, hlenCur_iff, hdl5_rd, hge_bits, hcnt_above5, hcnt_eq5, hmono5, hopt_cur5⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, hbits_val, _, _, _⟩ :=
      genBitlenRegs_inj_full (by omega) (by have := tk5.bounds; have := hS5.maxc_lt; omega) hr0_5
    have hbits_eq : bits5 = bitsVal := by
      injection hbits_val with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst bits5
    have hhm_eq : hm5 = hm := by
      have heq := hhm5_0.symm.trans hhm4; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv; have := hS5.hm_eq; have := hS.hm_eq
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst hm5
    have hJ_eq : J5 = J := by have := hS5.hm_eq; have := hS.hm_eq; omega
    subst J5
    have hH5_eq : ∀ q, hm ≤ q → q < HEAP_SIZE → H5 q = H q := by
      intro q hq1 hq2
      have heq := (hH5_0 q hq1 hq2).symm.trans (hH4 q hq1 hq2)
      injection heq with hv; injection hv with _ hbv; have hti := congrArg BitVec.toInt hbv
      have hk1 := hS5.kind q hq1 hq2; have hk2 := hS.kind q hq1 hq2; have := hS.hm_eq
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    have hbl5_eq : ∀ b ≤ 15, blFinal5 b = blFinal b := by
      intro b hb
      have heq := (hbl5_0 b hb).2.symm.trans (hbl4 b hb).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (by have := (hbl5_0 b hb).1; omega),
          bv16_tn_ofNat (by have := (hbl4 b hb).1; omega)] at htn; exact htn
    have hfreq5_eq : ∀ i ≤ maxCode, freq5 i = freq i := by
      intro i hi
      have heq := (hfreq5_0 i hi).2.symm.trans (hfreq4 i hi).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (hfreq5_0 i hi).1, bv16_tn_ofNat (hfreq4 i hi).1] at htn; exact htn
    have hlen0_5_eq : ∀ i ≤ maxCode, len0_5 i = len0 i := by
      intro i hi
      have heq := (hlen0_5_rd i hi).2.symm.trans (hlen0_4 i hi).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (by have := (hlen0_5_rd i hi).1; omega),
          bv16_tn_ofNat (by have := (hlen0_4 i hi).1; omega)] at htn; exact htn
    have hrs0_eq : rs64 (fun i => if 1 ≤ len0_5 i then BitVec.ofNat 64 (freq5 i) * BitVec.ofNat 64 (len0_5 i + tk.extraFn i) else 0#64) (maxCode + 1) =
        rs64 (fun i => if 1 ≤ len0 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len0 i + tk.extraFn i) else 0#64) (maxCode + 1) := by
      apply rs64_congr; intro i hi; rw [hlen0_5_eq i (by omega), hfreq5_eq i (by omega)]
    have hoptBase_eq : optBase5 = optBase := by
      have heq := hopt0_5_rd.symm.trans hopt0_4
      injection heq with hv; injection hv with _ hbv
      rw [hrs0_eq] at hbv; bv_omega
    subst optBase5
    rcases s5 with ⟨r5, stk5, m5, os5⟩
    dsimp only at hstk5 hos5 hr1_5 hbm5 hlenCur_rd hdl5_rd hopt_cur5
    subst stk5; subst os5; subst r5; subst n5
    obtain ⟨sblk5, hsb5, hmeta5, _⟩ := hbm5.blkRel sblk5_0 hsb5_0
    have hsrw5 : sblk5.perm = .rw := hmeta5.permEq.symm.trans hsrw5_0
    have hssz5 : 5968 ≤ sblk5.size := by rw [hmeta5.sizeEq]; exact hssz5_0
    have hsba5 : sblk5.baseAddr.toNat % 8 = 0 := by rw [hmeta5.baseAddrEq]; exact hsba5_0
    have hbl_b_le : blFinal5 bitsVal ≤ maxCode + 1 := (hbl5_0 bitsVal (by omega)).1
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := nVal) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hnz : nVal ≠ 0
    · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hbody := genBitlen_loop5_body_vc (contracts := contracts) (baseEnv := baseEnv) (osE := osE)
        (h0 := h0) (blFinal := blFinal)
        (r_m0 := r_m0) (r_xbits0 := r_xbits0) (r_f0 := r_f0) (r_m := r_m)
        h hb1 hbL hh5_1 hh5_2 hnz hn_le_bl hbl_b_le hS5
        hsb5_0 hsrw5_0 hssz5_0 hsba5_0 hr0_5 hhm5_0 hbl5_0 hlen0_5_rd hopt0_5_rd
        hpref5 hH5_0 hfreq5_0 hbm5 hsb5 hsrw5 hssz5 hsba5
        hlenCur_rd hlenCur_iff hdl5_rd hge_bits hcnt_above5 hcnt_eq5 hmono5 hopt_cur5
      dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt] at hbody
      exact hbody _ _
    · rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hn0 : nVal = 0 := Classical.not_not.mp hnz
      subst hn0
      rw [Nat.add_zero] at hpref5
      have hpref_H : nLeavesPrefix H hm maxCode hVal = rs blFinal bitsVal := by
        have h1 : nLeavesPrefix H hm maxCode hVal = nLeavesPrefix H5 hm maxCode hVal := by
          unfold nLeavesPrefix
          exact rs_congr (fun i hi => by rw [hH5_eq (hm + 1 + i) (by omega) (by omega)])
        rw [h1, hpref5]
        exact rs_congr (fun b hb => hbl5_eq b (by omega))
      rw [Nat.sub_zero, hbl5_eq bitsVal (by omega)] at hcnt_eq5
      have hiff_H : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur i := by
        intro i hi; rw [← hlenCur_iff i hi]
        exact ⟨fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH5_eq q (by omega) b).trans c⟩,
               fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH5_eq q (by omega) b).symm.trans c⟩⟩
      have hopt_H : Sem.readVal prog.tags m5 stBid 5912 (.int .u64) =
          some (.int .u64 (optBase + rs64 (fun i =>
            if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
            (maxCode + 1))) := by
        rw [hopt_cur5]; congr 3; apply rs64_congr; intro i hi; rw [hfreq5_eq i (by omega)]
      exact hexit m5 hVal lenCur r_m r_xb r_f hh5_1 hh5_2 hpref_H hbm5 hlenCur_rd hiff_H hdl5_rd
        (fun q a b hle => by rw [← hH5_eq q (by omega) b]; exact hge_bits q a b (by rwa [hH5_eq q (by omega) b]))
        (fun b hb1' hb2' => by
          rw [← hbl5_eq b (by omega), ← hcnt_above5 b hb1' hb2']
          apply rs_congr; intro q hq
          by_cases hge : hVal ≤ q
          · rw [hH5_eq q (by omega) hq]
          · simp [hge])
        (by
          rw [← hcnt_eq5]; apply rs_congr; intro q hq
          by_cases hge : hVal ≤ q
          · rw [hH5_eq q (by omega) hq]
          · simp [hge])
        (fun q1 q2 h1 h12 h2 hle1 hle2 => by
          rw [← hH5_eq q1 (by omega) (by omega), ← hH5_eq q2 (by omega) h2]
          exact hmono5 q1 q2 h1 h12 h2 (by rwa [hH5_eq q1 (by omega) (by omega)]) (by rwa [hH5_eq q2 (by omega) h2]))
        hopt_H

/-! ## 3. Loop 4 (`for (bits = max_length; bits != 0; bits--)`) Modular Proof -/

/-- Single step of Loop 4 when `bitsVal ≠ 0` (`n = s->bl_count[bits]; while (n != 0) ...; bits--`). -/
private theorem genBitlen_loop4_step_vc {prog : Prog} {gEnv : Env} {m0 m4_0 m4 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env} {s0_4 : SymState}
    {stBid ebBid : BlockId} {sblk4_i sblk4 : Block} {tk : TreeKind}
    {hm J maxCode bitsVal hVal : Nat} {H H4 freq freq4 blFinal blFinal4 len0_4 lenCur : Nat → Nat}
    {optLen0 : BitVec 64}
    {stVal r_n0 r_bits0 r_xb0 r_f0 r_n0_4 r_bits0_4 r_xb0_4 r_f0_4 r_n4 r_m4 r_xb4 r_f4 : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hs0_4 : s0_4 = {
      regs := genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef
        r_bits0 r_xb0 r_f0 (.int .i32 0),
      stack := [], mem := m4_0, os := os })
    (hr0_4 : s0_4.regs = genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0_4 .undef r_bits0_4 r_xb0_4 r_f0_4 (.int .i32 0))
    (hsb4_i : m4_0.blocks stBid = some sblk4_i) (hsrw4_i : sblk4_i.perm = .rw)
    (hssz4_i : 5968 ≤ sblk4_i.size) (hsba4_i : sblk4_i.baseAddr.toNat % 8 = 0)
    (hsb4 : m4.blocks stBid = some sblk4) (hsrw4 : sblk4.perm = .rw)
    (hssz4 : 5968 ≤ sblk4.size) (hsba4 : sblk4.baseAddr.toNat % 8 = 0)
    (hb1 : 1 ≤ bitsVal) (hbits_le : bitsVal ≤ tk.maxLen)
    (hh4_1 : hm + 1 ≤ hVal) (hh4_2 : hVal ≤ HEAP_SIZE)
    (hS : PShape H hm J tk.elems maxCode) (hS4 : PShape H4 hm J tk.elems maxCode)
    (hH4_eq : ∀ q, hm ≤ q → q < HEAP_SIZE → H4 q = H q)
    (hbl4_eq : ∀ b ≤ 15, blFinal4 b = blFinal b)
    (hfreq4_eq : ∀ i ≤ maxCode, freq4 i = freq i)
    (hbl4_0 : ∀ b ≤ 15, blFinal b ≤ maxCode + 1)
    (hhm4_i : Sem.readVal prog.tags m4_0 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hbl4_i : ∀ b ≤ 15, blFinal4 b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal4 b))))
    (hH4_i : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H4 q))))
    (hfreq4_i : ∀ i ≤ maxCode, freq4 i < 65536 ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq4 i))))
    (hlen0_4_rd : ∀ i ≤ maxCode, len0_4 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len0_4 i))))
    (hopt0_4_rd : Sem.readVal prog.tags m4_0 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ len0_4 i then BitVec.ofNat 64 (freq4 i) * BitVec.ofNat 64 (len0_4 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hpref4 : nLeavesPrefix H4 hm maxCode hVal = rs blFinal4 (bitsVal + 1))
    (hbm4 : BlkMut m4_0 m4 stBid (GenBitlenPass3Mod tk maxCode))
    (hlenCur_rd : ∀ i ≤ maxCode, lenCur i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m4 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenCur i))))
    (hlenCur_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H4 q = i) ↔ 1 ≤ lenCur i)
    (hdl4_rd : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m4 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hgt_bits4 : ∀ q, hVal ≤ q → q < HEAP_SIZE → H4 q ≤ maxCode → bitsVal < lenCur (H4 q))
    (hcnt_above4 : ∀ b, bitsVal < b → b ≤ tk.maxLen →
      rs (fun q => if hVal ≤ q ∧ H4 q ≤ maxCode ∧ lenCur (H4 q) = b then 1 else 0) HEAP_SIZE = blFinal4 b)
    (hmono4 : ∀ q1 q2, hVal ≤ q1 → q1 < q2 → q2 < HEAP_SIZE → H4 q1 ≤ maxCode → H4 q2 ≤ maxCode →
      lenCur (H4 q1) ≤ lenCur (H4 q2))
    (hopt_cur4 : Sem.readVal prog.tags m4 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ lenCur i then BitVec.ofNat 64 (freq4 i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
        (maxCode + 1)))) :
    match annStmtAt (genBitlenStmts prog) 17 with
    | .forLoop _ _ (some step4) body4 inv4 meas4 =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let postStep := fun s2 : SymState =>
        vcExprDiscard prog zlibPointerConfig contracts baseEnv s2 [] [] step4
          fun s3 _ _ => if true then meas4 s3 < bitsVal ∧ inv4 s0_4 (meas4 s3) s3 else inv4 s0_4 0 s3
      vcStmtGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postStep, onBreak := ob, onContinue := postStep,
          onReturn := oret, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal)) r_n4 r_m4
            (.int .i32 (BitVec.ofInt IntKind.i32.bits bitsVal)) r_xb4 r_f4 (.int .i32 0),
          stack := [], mem := m4, os := os }
        body4
    | _ => True := by
  have htk_b := tk.bounds
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc_lt := hS.maxc_lt
  have hsz_u16 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  subst hs0_4
  have hbl_m4 : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags m4 stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal b))) := fun b hb =>
    ⟨hbl4_0 b hb, (hbm4.readVal_nat_unchanged hsb4_i (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
      (by rw [← hbl4_eq b hb]; exact (hbl4_i b hb).2)⟩
  have hhm_m4 : Sem.readVal prog.tags m4 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) :=
    (hbm4.readVal_nat_unchanged (off := 5304) hsb4_i (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hhm4_i
  have hH_m4 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m4 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))) := fun q hq1 hq2 =>
    (hbm4.readVal_nat_unchanged hsb4_i (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
      (by rw [← hH4_eq q hq1 hq2]; exact hH4_i q hq1 hq2)
  have hfreq_m4 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m4 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))) := fun i hi =>
    ⟨by rw [← hfreq4_eq i hi]; exact (hfreq4_i i hi).1,
     (hbm4.readVal_nat_unchanged hsb4_i (by omega) (by
       rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
       (by rw [← hfreq4_eq i hi]; exact (hfreq4_i i hi).2)⟩
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  intro ob oret og
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (blFinal bitsVal))) rfl rfl ⟨_, rfl⟩ ?_ ?_
  · refine vcExprR_arr_elem (baseOff := 2976) (el := .typedef "ush" (.int .u16)) (k := .u16) (elemSz := 2)
      rfl hsz_u16 (by decide) hsb4 (by omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsb4 fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (hbl_m4 bitsVal (by omega)).2
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl
        (u16_to_i32_cast_eq (by have := (hbl_m4 bitsVal (by omega)).1; omega))⟩
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  have hpref4_H : nLeavesPrefix H hm maxCode hVal = rs blFinal bitsVal + blFinal bitsVal := by
    have h1 : nLeavesPrefix H hm maxCode hVal = nLeavesPrefix H4 hm maxCode hVal := by
      unfold nLeavesPrefix; exact rs_congr (fun i hi => by rw [hH4_eq (hm + 1 + i) (by omega) (by omega)])
    have h2 : rs blFinal4 (bitsVal + 1) = rs blFinal (bitsVal + 1) :=
      rs_congr (fun b hb => hbl4_eq b (by omega))
    rw [h1, hpref4, h2, rs_succ]
  have hiff_H : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur i := by
    intro i hi; rw [← hlenCur_iff i hi]
    exact ⟨fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).trans c⟩,
           fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).symm.trans c⟩⟩
  have hopt_H : Sem.readVal prog.tags m4 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
        (maxCode + 1))) := by
    rw [hopt_cur4]; congr 3; apply rs64_congr; intro i hi; rw [hfreq4_eq i (by omega)]
  refine genBitlen_loop5_vc h rfl hsb4 hsrw4 hssz4 hsba4 hb1 hbits_le hh4_1 hh4_2
    hS hhm_m4 hbl_m4 hlenCur_rd hopt_H hpref4_H hH_m4 hfreq_m4 hiff_H hdl4_rd rfl
    (fun q a b hle => by rw [← hH4_eq q (by omega) b]; exact hgt_bits4 q a b (by rwa [hH4_eq q (by omega) b]))
    (fun b hb1' hb2' => by
      rw [← hbl4_eq b (by omega), ← hcnt_above4 b hb1' hb2']
      apply rs_congr; intro q hq
      by_cases hge : hVal ≤ q
      · rw [hH4_eq q (by omega) hq]
      · simp [hge])
    (fun q1 q2 h1 h12 h2 hle1 hle2 => by
      rw [← hH4_eq q1 (by omega) (by omega), ← hH4_eq q2 (by omega) h2]
      exact hmono4 q1 q2 h1 h12 h2 (by rwa [hH4_eq q1 (by omega) (by omega)]) (by rwa [hH4_eq q2 (by omega) h2]))
    ?_
  intro mEnd hEnd lenEnd r_mEnd r_xbEnd r_fEnd hhEnd1 hhEnd2 hprefEnd hbm4End
    hlenEnd_rd hlenEnd_iff hdlEnd_rd hgeEnd hcnt_aboveEnd hcnt_eqEnd hmonoEnd hoptEnd
  dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
    List.take_zero, List.map_nil, freeStack_nil]
  refine vcD_var_incDec_i32 (op := .postDec) (a := bitsVal) (a' := (bitsVal - 1 : Nat))
    rfl (by dsimp only; omega) (by omega) (by omega) ?_
  have hprefEnd_4 : nLeavesPrefix H4 hm maxCode hEnd = rs blFinal4 ((bitsVal - 1) + 1) := by
    rw [show (bitsVal - 1) + 1 = bitsVal by omega]
    have h1 : nLeavesPrefix H4 hm maxCode hEnd = nLeavesPrefix H hm maxCode hEnd := by
      unfold nLeavesPrefix; exact rs_congr (fun i hi => by rw [hH4_eq (hm + 1 + i) (by omega) (by omega)])
    rw [h1, hprefEnd]; exact rs_congr (fun b hb => (hbl4_eq b (by omega)).symm)
  have hiff_4 : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H4 q = i) ↔ 1 ≤ lenEnd i := by
    intro i hi; rw [← hlenEnd_iff i hi]
    exact ⟨fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).symm.trans c⟩,
           fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).trans c⟩⟩
  have hoptEnd_4 : Sem.readVal prog.tags mEnd stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ lenEnd i then BitVec.ofNat 64 (freq4 i) * BitVec.ofNat 64 (lenEnd i + tk.extraFn i) else 0#64)
        (maxCode + 1))) := by
    rw [hoptEnd]; congr 3; apply rs64_congr; intro i hi; rw [hfreq4_eq i (by omega)]
  refine ⟨by rw [show (gbLoop4Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((bitsVal - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
    stBid, ebBid, sblk4_i, tk, hm, J, maxCode, bitsVal - 1, hEnd,
    H4, freq4, blFinal4, len0_4, lenEnd, optLen0,
    stVal, r_n0_4, r_bits0_4, r_xb0_4, r_f0_4, .int .i32 0, r_mEnd, r_xbEnd, r_fEnd,
    rfl, rfl, rfl, hsb4_i, hsrw4_i, hssz4_i, hsba4_i, hr0_4, rfl,
    by omega, by rw [show (gbLoop4Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((bitsVal - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
    hhEnd1, hhEnd2, hS4, hhm4_i, hlen0_4_rd, hopt0_4_rd,
    hprefEnd_4, hbl4_i, hH4_i, hfreq4_i,
    (hbm4.trans hbm4End).mono (fun _ hoff => hoff.elim id id),
    hlenEnd_rd, hiff_4, hdlEnd_rd,
    fun q hq1 hq2 hle => by
      rw [hH4_eq q (by omega) hq2] at hle ⊢; have := hgeEnd q hq1 hq2 hle; omega,
    fun b hb1' hb2' => by
      rw [hbl4_eq b (by omega)]
      by_cases eb : b = bitsVal
      · subst eb; rw [← hcnt_eqEnd]; apply rs_congr; intro q hq
        by_cases hge : hEnd ≤ q
        · rw [hH4_eq q (by omega) hq]
        · simp [hge]
      · rw [← hcnt_aboveEnd b (by omega) hb2']; apply rs_congr; intro q hq
        by_cases hge : hEnd ≤ q
        · rw [hH4_eq q (by omega) hq]
        · simp [hge],
    fun q1 q2 h1 h12 h2 hle1 hle2 => by
      rw [hH4_eq q1 (by omega) (by omega), hH4_eq q2 (by omega) h2]
      exact hmonoEnd q1 q2 h1 h12 h2 (by rwa [← hH4_eq q1 (by omega) (by omega)]) (by rwa [← hH4_eq q2 (by omega) h2]),
    hoptEnd_4⟩

private theorem genBitlen_loop4_vc {prog : Prog} {gEnv : Env} {m0 mInit m4_0 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk4_0 : Block} {tk : TreeKind}
    {hm J maxCode : Nat} {H freq cl blFinal len1 : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n0 r_bits0 r_xb0 r_f0 : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsb4_0 : m4_0.blocks stBid = some sblk4_0) (hsrw4_0 : sblk4_0.perm = .rw)
    (hssz4_0 : 5968 ≤ sblk4_0.size) (hsba4_0 : sblk4_0.baseAddr.toNat % 8 = 0)
    (hbm_init : BlkMut mInit m4_0 stBid (GenBitlenModByte tk maxCode))
    (hmc_mInit : Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhm_mInit : Sem.readVal prog.tags mInit stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_mInit : Sem.readVal prog.tags mInit stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_mInit : Sem.readVal prog.tags mInit stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_mInit : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_mInit : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hS : PShape H hm J tk.elems maxCode)
    (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hov_pos : 0 < ovfC H hm J tk.elems tk.maxLen cl)
    (hblFinal_eq : blFinal = repairIter tk.maxLen (ovfC H hm J tk.elems tk.maxLen cl / 2) (blC H hm J maxCode cl))
    (hbl0 : blFinal 0 = 0)
    (hbl_hi : ∀ b, tk.maxLen < b → b ≤ 15 → blFinal b = 0)
    (hkc_L : kc blFinal tk.maxLen = 2 ^ tk.maxLen)
    (hkc_15 : kc blFinal 15 = 2 ^ 15)
    (htot_bl : rs blFinal (tk.maxLen + 1) = nLeaves H hm J maxCode)
    (hbl4_0 : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal b))))
    (hhm4_0 : Sem.readVal prog.tags m4_0 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hH4_0 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq4_0 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hlen1_rd : ∀ i ≤ maxCode, len1 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len1 i))))
    (hlen1_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ len1 i)
    (hdl4_0 : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m4_0 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hopt4_0 : Sem.readVal prog.tags m4_0 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len1 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hstat4_0 : Sem.readVal prog.tags m4_0 stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64)
        (maxCode + 1) else 0#64))) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
      { normal := fun s' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xb0 r_f0 (.int .i32 0),
        stack := [], mem := m4_0, os := os }
      ((genBitlenStmts prog).drop 17) := by
  have htk_b := tk.bounds
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc_lt := hS.maxc_lt
  have hm_eq := hS.hm_eq
  have hJ1 := hS.J1
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_forLoop_mk]
  dsimp only
  constructor
  · refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) rfl rfl ⟨_, rfl⟩
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl
        (bv32_cast_eq (by omega) (by omega))⟩) ?_
    have hpref_init : nLeavesPrefix H hm maxCode HEAP_SIZE = rs blFinal (tk.maxLen + 1) := by
      unfold nLeavesPrefix
      rw [show HEAP_SIZE - (hm + 1) = 2 * J by omega]; exact htot_bl.symm
    exact ⟨stBid, ebBid, sblk4_0, tk, hm, J, maxCode, tk.maxLen, HEAP_SIZE,
      H, freq, blFinal, len1, len1, optLen0, stVal, r_n0, r_bits0, r_xb0, r_f0, r_n0, .undef, r_xb0, r_f0,
      rfl, rfl, rfl, hsb4_0, hsrw4_0, hssz4_0, hsba4_0, rfl, rfl,
      Nat.le_refl _, by rw [show (gbLoop4Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits (tk.maxLen : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      by omega, Nat.le_refl _,
      hS, hhm4_0, hlen1_rd, hopt4_0,
      hpref_init, hbl4_0, hH4_0, hfreq4_0,
      (BlkMut.refl m4_0 stBid).mono (fun _ hc => False.elim hc),
      hlen1_rd, hlen1_iff, hdl4_0,
      fun _ h1 h2 _ => by omega, fun _ h1 h2 => by omega, fun _ _ h1 _ _ _ _ => by omega, hopt4_0⟩
  · rintro n4 s4 ⟨stBid4, ebBid4, sblk4_i, tk4, hm4, J4, maxCode4, bitsVal, hVal,
      H4, freq4, blFinal4, len0_4, lenCur, optBase4,
      stVal4, r_n0_4, r_bits0_4, r_xb0_4, r_f0_4, r_n4, r_m4, r_xb4, r_f4,
      hstk4, _, hos4, hsb4_i, hsrw4_i, hssz4_i, hsba4_i, hr0_4, hr1_4,
      hbits_le, hn4_eq, hh4_1, hh4_2, hS4, hhm4_i, hlen0_4_rd, hopt0_4_rd,
      hpref4, hbl4_i, hH4_i, hfreq4_i, hbm4, hlenCur_rd, hlenCur_iff, hdl4_rd,
      hgt_bits4, hcnt_above4, hmono4, hopt_cur4⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, _, _⟩ :=
      genBitlenRegs_inj_full (by omega) (by have := tk4.bounds; have := hS4.maxc_lt; omega) hr0_4
    have hhm_eq : hm4 = hm := by
      have heq := hhm4_i.symm.trans hhm4_0; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv; have := hS4.hm_eq
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst hm4
    have hJ_eq : J4 = J := by have := hS4.hm_eq; omega
    subst J4
    have hH4_eq : ∀ q, hm ≤ q → q < HEAP_SIZE → H4 q = H q := by
      intro q hq1 hq2
      have heq := (hH4_i q hq1 hq2).symm.trans (hH4_0 q hq1 hq2)
      injection heq with hv; injection hv with _ hbv; have hti := congrArg BitVec.toInt hbv
      have hk1 := hS4.kind q hq1 hq2; have hk2 := hS.kind q hq1 hq2
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    have hbl4_eq : ∀ b ≤ 15, blFinal4 b = blFinal b := by
      intro b hb
      have heq := (hbl4_i b hb).2.symm.trans (hbl4_0 b hb).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (by have := (hbl4_i b hb).1; omega),
          bv16_tn_ofNat (by have := (hbl4_0 b hb).1; omega)] at htn; exact htn
    have hfreq4_eq : ∀ i ≤ maxCode, freq4 i = freq i := by
      intro i hi
      have heq := (hfreq4_i i hi).2.symm.trans (hfreq4_0 i hi).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (hfreq4_i i hi).1, bv16_tn_ofNat (hfreq4_0 i hi).1] at htn; exact htn
    have hlen0_4_eq : ∀ i ≤ maxCode, len0_4 i = len1 i := by
      intro i hi
      have heq := (hlen0_4_rd i hi).2.symm.trans (hlen1_rd i hi).2
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      rw [bv16_tn_ofNat (by have := (hlen0_4_rd i hi).1; omega),
          bv16_tn_ofNat (by have := (hlen1_rd i hi).1; omega)] at htn; exact htn
    have hrs0_eq : rs64 (fun i => if 1 ≤ len0_4 i then BitVec.ofNat 64 (freq4 i) * BitVec.ofNat 64 (len0_4 i + tk.extraFn i) else 0#64) (maxCode + 1) =
        rs64 (fun i => if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len1 i + tk.extraFn i) else 0#64) (maxCode + 1) := by
      apply rs64_congr; intro i hi; rw [hlen0_4_eq i (by omega), hfreq4_eq i (by omega)]
    have hoptBase_eq : optBase4 = optLen0 := by
      have heq := hopt0_4_rd.symm.trans hopt4_0
      injection heq with hv; injection hv with _ hbv
      rw [hrs0_eq] at hbv; bv_omega
    subst optBase4
    rcases s4 with ⟨r4, stk4, m4, os4⟩
    dsimp only at hstk4 hos4 hr1_4 hbm4 hlenCur_rd hdl4_rd hopt_cur4
    subst stk4; subst os4; subst r4; subst n4
    obtain ⟨sblk4, hsb4, hmeta4, _⟩ := hbm4.blkRel sblk4_i hsb4_i
    have hsrw4 : sblk4.perm = .rw := hmeta4.permEq.symm.trans hsrw4_i
    have hssz4 : 5968 ≤ sblk4.size := by rw [hmeta4.sizeEq]; exact hssz4_i
    have hsba4 : sblk4.baseAddr.toNat % 8 = 0 := by rw [hmeta4.baseAddrEq]; exact hsba4_i
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := bitsVal) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hbz : bitsVal ≠ 0
    · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hstep := genBitlen_loop4_step_vc (contracts := contracts) (baseEnv := baseEnv) (os := os)
        (r_n4 := r_n4) (r_m4 := r_m4) (r_xb4 := r_xb4) (r_f4 := r_f4)
        h rfl hr0_4 hsb4_i hsrw4_i hssz4_i hsba4_i
        hsb4 hsrw4 hssz4 hsba4 (by omega) hbits_le hh4_1 hh4_2 hS hS4
        hH4_eq hbl4_eq hfreq4_eq (fun b hb => (hbl4_0 b hb).1)
        hhm4_i hbl4_i hH4_i hfreq4_i hlen0_4_rd hopt0_4_rd hpref4 hbm4
        hlenCur_rd hlenCur_iff hdl4_rd hgt_bits4 hcnt_above4 hmono4 hopt_cur4
      dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt] at hstep
      exact hstep _ _ _
    · rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hb0_eq : bitsVal = 0 := Classical.not_not.mp hbz
      subst hb0_eq
      dsimp only [SymState.exitBlock, SymState.exitFn, List.take, List.map, Mem.freeStack]
      have hpref_zero : nLeavesPrefix H hm maxCode hVal = 0 := by
        have h1 : nLeavesPrefix H hm maxCode hVal = nLeavesPrefix H4 hm maxCode hVal := by
          unfold nLeavesPrefix; exact rs_congr (fun i hi => by rw [hH4_eq (hm + 1 + i) (by omega) (by omega)])
        rw [h1, hpref4, rs_succ, rs_zero, Nat.zero_add, hbl4_eq 0 (by decide), hbl0]
      have hnone : ∀ q, hm < q → q < hVal → maxCode < H q := nLeavesPrefix_zero_none hpref_zero
      have hiff_H : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ lenCur i := by
        intro i hi; rw [← hlenCur_iff i hi]
        exact ⟨fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).trans c⟩,
               fun ⟨q, a, b, c⟩ => ⟨q, a, b, (hH4_eq q (by omega) b).symm.trans c⟩⟩
      have hcnt_all : ∀ b, 1 ≤ b → b ≤ 15 → countBefore lenCur b (maxCode + 1) = blFinal b :=
        genBitlen_pass3_counts hS htk_b.2.2.2.2.2.2.2.2.1 hbl_hi
          (fun i hi => (hlenCur_rd i hi).1) hiff_H hnone hh4_1 hh4_2
          (fun b hb1' hb2' => by
            rw [← hbl4_eq b (by omega), ← hcnt_above4 b hb1' hb2']
            apply rs_congr; intro q hq
            by_cases hge : hVal ≤ q
            · rw [hH4_eq q (by omega) hq]
            · simp [hge])
      have hbm_final : BlkMut mInit m4 stBid (GenBitlenModByte tk maxCode) :=
        (hbm_init.trans hbm4).mono (fun off hoff => by
          rcases hoff with h1 | (⟨i, hi, hle, h2a, h2b⟩ | h3)
          · exact h1
          · exact Or.inl ⟨i, hi, Or.inl hle, h2a, h2b⟩
          · exact Or.inr (Or.inr (Or.inl h3)))
      have hbl_m4 : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
          Sem.readVal prog.tags m4 stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (blFinal b))) := fun b hb =>
        ⟨(hbl4_0 b hb).1, (hbm4.readVal_nat_unchanged hsb4_i (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
          (by rw [← hbl4_eq b hb]; exact (hbl4_i b hb).2)⟩
      have hopt_m4 : Sem.readVal prog.tags m4 stBid 5912 (.int .u64) =
          some (.int .u64 (optLen0 + rs64 (fun i =>
            if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (lenCur i + tk.extraFn i) else 0#64)
            (maxCode + 1))) := by
        rw [hopt_cur4]; congr 3; apply rs64_congr; intro i hi; rw [hfreq4_eq i (by omega)]
      have hstat_m4 : Sem.readVal prog.tags m4 stBid 5920 (.int .u64) =
          some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
            if 1 ≤ lenCur i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64)
            (maxCode + 1) else 0#64)) := by
        have hrd : Sem.readVal prog.tags m4 stBid 5920 (.int .u64) = _ :=
          (hbm4.readVal_nat_unchanged (off := 5920) hsb4_i (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hstat4_0
        refine hrd.trans ?_
        apply congrArg (fun x : BitVec 64 => some (Val.int .u64 (staticLen0 + x)))
        cases tk.hasStatic
        · rfl
        · simp only [↓reduceIte]; apply rs64_congr; intro i hi
          have h12 : (1 ≤ len1 i) ↔ (1 ≤ lenCur i) := (hlen1_iff i (by omega)).symm.trans (hiff_H i (by omega))
          by_cases h1 : 1 ≤ len1 i
          · rw [ite_eq_left h1, ite_eq_left (h12.mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 (h12.mpr hc))]
      exact ⟨rfl, rfl, stBid, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
        cl, blFinal, lenCur, rfl,
        hmc_mInit, hhm_mInit, hopt_mInit, hstat_mInit, hH_mInit, hfreq_mInit,
        hS, hC, hblFinal_eq, hbm_final, hbl0, hbl_hi, hkc_L, hkc_15,
        hbl_m4, hlenCur_rd, hiff_H, hdl4_rd, hcnt_all,
        fun hz => False.elim (Nat.ne_of_gt hov_pos hz),
        fun _ q1 q2 hq1 h12 hq2 hle1 hle2 => by
          have hge1 : hVal ≤ q1 := by
            apply Classical.byContradiction; intro hlt; have := hnone q1 hq1 (by omega); omega
          rw [← hH4_eq q1 (by omega) (by omega), ← hH4_eq q2 (by omega) hq2]
          exact hmono4 q1 q2 hge1 h12 hq2 (by rwa [hH4_eq q1 (by omega) (by omega)]) (by rwa [hH4_eq q2 (by omega) hq2]),
        hopt_m4, hstat_m4⟩

/-! ## 4. Loop 2 & Loop 3 (`do { ... } while (overflow > 0)`) Modular Proof -/

/-- Post-Loop-3 `bl_count` Kraft-repair updates + `overflow -= 2` + Loop 2 condition & Loop 4 handoff. -/
private theorem genBitlen_loop3_after_vc {prog : Prog} {gEnv : Env} {m0 mInit mC m2r : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblkC2 sblk2r : Block} {tk : TreeKind}
    {hm J maxCode R M0 : Nat} {H freq cl c0 c len1 : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64}
    {stVal r_n0 r_bits0 r_xb0 r_f0 r_n0_2 r_bits0_2 r_xb0_2 r_f0_2 r_n2 r_xb2 r_f2 : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbC2 : mC.blocks stBid = some sblkC2) (hsrwC2 : sblkC2.perm = .rw)
    (hsszC2 : 5968 ≤ sblkC2.size) (hsbaC2 : sblkC2.baseAddr.toNat % 8 = 0)
    (hsb2r : m2r.blocks stBid = some sblk2r) (hsrw2r : sblk2r.perm = .rw)
    (hssz2r : 5968 ≤ sblk2r.size) (hsba2r : sblk2r.baseAddr.toNat % 8 = 0)
    (hbm_mC : BlkMut mInit mC stBid (GenBitlenModByte tk maxCode))
    (hbm2 : BlkMut mC m2r stBid (fun i => 2976 ≤ i ∧ i < 3008))
    (hr0_2 : genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xb0 r_f0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * M0 : Nat))) =
      genBitlenRegs stBid ebBid tk maxCode stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0_2 .undef r_bits0_2 r_xb0_2 r_f0_2
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * M0 : Nat))))
    (hmc_mInit : Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhm_mInit : Sem.readVal prog.tags mInit stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_mInit : Sem.readVal prog.tags mInit stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_mInit : Sem.readVal prog.tags mInit stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_mInit : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_mInit : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hS : PShape H hm J tk.elems maxCode)
    (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hov_pos : 0 < ovfC H hm J tk.elems tk.maxLen cl)
    (hM0_def : M0 = ovfC H hm J tk.elems tk.maxLen cl / 2)
    (hR1 : 1 ≤ R) (hRM0 : R ≤ M0) (hM0_le : M0 ≤ 573)
    (hkc_M0 : kc (blC H hm J maxCode cl) tk.maxLen = 2 ^ tk.maxLen + M0)
    (htot : rs (blC H hm J maxCode cl) (tk.maxLen + 1) = nLeaves H hm J maxCode)
    (hbl0 : blC H hm J maxCode cl 0 = 0)
    (hcL0 : M0 + 1 ≤ blC H hm J maxCode cl tk.maxLen)
    (hbl_hi : ∀ b, tk.maxLen < b → b ≤ 15 → blC H hm J maxCode cl b = 0)
    (hbl_is : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (blC H hm J maxCode cl b))))
    (hhm_mC : Sem.readVal prog.tags mC stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hH_mC : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_mC : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hlen1_rd : ∀ i ≤ maxCode, len1 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len1 i))))
    (hlen1_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ len1 i)
    (hdl_mC : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hopt_mC : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len1 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hstat_mC : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64)
        (maxCode + 1) else 0#64)))
    (hc0_rd : ∀ b ≤ 15, c0 b ≤ tk.elems ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (c0 b))))
    (hc_eq : c = repairIter tk.maxLen (M0 - R) c0)
    (hc_hi : ∀ b, tk.maxLen < b → b ≤ 15 → c b = 0)
    (hc_le_el : ∀ b ≤ 15, c b ≤ tk.elems)
    (hc_rd : ∀ b ≤ 15, Sem.readVal prog.tags m2r stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (c b))))
    (hdp_1 : 1 ≤ deepest c (tk.maxLen - 1))
    (hdp_lt : deepest c (tk.maxLen - 1) < tk.maxLen)
    (hdp_c : 1 ≤ c (deepest c (tk.maxLen - 1)))
    (hkc_c' : kc (repairStep tk.maxLen c) tk.maxLen = 2 ^ tk.maxLen + (R - 1))
    (htot_c' : rs (repairStep tk.maxLen c) (tk.maxLen + 1) = rs c (tk.maxLen + 1))
    (htot_c : rs c (tk.maxLen + 1) ≤ tk.elems)
    (hcL : R + 1 ≤ c tk.maxLen)
    (hc0' : repairStep tk.maxLen c 0 = 0)
    (hcL' : R ≤ repairStep tk.maxLen c tk.maxLen) :
    match (genBitlenStmts prog).drop 16 with
    | .doWhileLoop (.block (_ :: _ :: after3Stmts)) cond2 inv2 meas2 :: restAfter2 =>
      ∀ (og : String → SymState → Prop),
      let s0_2 : SymState := {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xb0 r_f0
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * M0 : Nat))),
        stack := [], mem := mC, os := os }
      let kOuter : ContPost := {
        normal := fun s' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      let kAfter2 : SymState → Prop := fun s'' =>
        vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void kOuter s'' restAfter2
      let postCond : SymState → Prop := fun s'' =>
        vcExprR prog zlibPointerConfig contracts baseEnv (s''.exitBlock s0_2.regs.length s0_2.stack.length) [] [] cond2
          fun cv _ s3 _ _ =>
            vcBranch cv (if true then meas2 s3 < R ∧ inv2 s0_2 (meas2 s3) s3 else inv2 s0_2 0 s3) (kAfter2 s3)
      vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postCond,
          onBreak := fun s'' => kAfter2 (s''.exitBlock s0_2.regs.length s0_2.stack.length),
          onContinue := postCond,
          onReturn := kOuter.onReturn, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n2 .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (deepest c (tk.maxLen - 1)))) r_xb2 r_f2
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * R : Nat))),
          stack := [], mem := m2r, os := os }
        after3Stmts
    | _ => True := by
  have htk_b := tk.bounds
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc_lt := hS.maxc_lt
  have hnl_le := nLeaves_le hS
  let dp : Nat := deepest c (tk.maxLen - 1)
  have hdp_lt' : dp < tk.maxLen := hdp_lt
  have hdp_1' : 1 ≤ dp := hdp_1
  have hdp_c' : 1 ≤ c dp := hdp_c
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop]
  intro og
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let c1f := updC c dp (c dp - 1)
  refine vcD_arr_incDec_u16 (baseOff := 2976) (op := .postDec) (el := .typedef "ush" (.int .u16))
    (idx := dp) (oldV := c dp) (newV := c dp - 1)
    rfl rfl hsb2r hsrw2r (by omega) (by omega) (by omega) (by omega)
    (by have := hc_le_el dp (by omega); omega) (by have := hc_le_el dp (by omega); omega) (by dsimp only; omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsb2r fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (hc_rd dp (by omega)) ?_
  intro mA hbmA hrdA; dsimp only at *
  obtain ⟨sblkA, hsbA, hmetaA, _⟩ := hbmA.blkRel sblk2r hsb2r
  have hc1_rd : ∀ b ≤ 15, Sem.readVal prog.tags mA stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (c1f b))) := by
    intro b hb; dsimp only [c1f, updC]
    by_cases e : b = dp
    · subst e; simp only [↓reduceIte]; exact hrdA
    · simp only [e, ↓reduceIte]
      exact (hbmA.readVal_nat_unchanged hsb2r (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hc_rd b hb)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let c2f := updC c1f (dp + 1) (c1f (dp + 1) + 2)
  have hc1_dp1 : c1f (dp + 1) ≤ tk.elems := by
    dsimp only [c1f, updC]; rw [ite_eq_right (by omega)]; exact hc_le_el (dp + 1) (by omega)
  refine vcD_arr_addEq_u16 (baseOff := 2976) (el := .typedef "ush" (.int .u16))
    (idx := dp + 1) (oldV := c1f (dp + 1)) (delta := 2)
    rfl rfl hsbA (hmetaA.permEq.symm.trans hsrw2r) (by rw [hmetaA.baseAddrEq]; omega) (by omega)
    (by rw [hmetaA.sizeEq]; omega) (by omega) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsbA fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by
      rw [vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := dp) (b := 1) (res := (dp + 1 : Nat)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega)
        ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, .i32, _, rfl, rfl, by decide⟩)
    (hc1_rd (dp + 1) (by omega)) ?_
  intro mB hbmB hrdB; dsimp only at *
  obtain ⟨sblkB, hsbB, hmetaB, _⟩ := hbmB.blkRel sblkA hsbA
  have hc2_rd : ∀ b ≤ 15, Sem.readVal prog.tags mB stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (c2f b))) := by
    intro b hb; dsimp only [c2f, updC]
    by_cases e : b = dp + 1
    · subst e; simp only [↓reduceIte]; exact hrdB
    · simp only [e, ↓reduceIte]
      exact (hbmB.readVal_nat_unchanged hsbA (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hc1_rd b hb)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hc2_L_bounds : 1 ≤ c2f tk.maxLen ∧ c2f tk.maxLen ≤ tk.elems + 2 := by
    dsimp only [c2f, c1f, updC]
    by_cases e1 : tk.maxLen = dp + 1
    · simp only [e1, ↓reduceIte, show dp + 1 ≠ dp by omega]
      have := hc_le_el (dp + 1) (by omega); omega
    · simp only [e1, show tk.maxLen ≠ dp by omega, ↓reduceIte]
      have := hc_le_el tk.maxLen (by omega); omega
  refine vcD_arr_incDec_u16 (baseOff := 2976) (op := .postDec) (el := .typedef "ush" (.int .u16))
    (idx := tk.maxLen) (oldV := c2f tk.maxLen) (newV := c2f tk.maxLen - 1)
    rfl rfl hsbB (hmetaB.permEq.symm.trans (hmetaA.permEq.symm.trans hsrw2r))
    (by rw [hmetaB.baseAddrEq, hmetaA.baseAddrEq]; omega) (by omega)
    (by rw [hmetaB.sizeEq, hmetaA.sizeEq]; omega) (by omega)
    (by omega) (by omega) (by dsimp only; omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsbB fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (hc2_rd tk.maxLen (by omega)) ?_
  intro mD hbmD hrdD; dsimp only at *
  have hc'_rd : ∀ b ≤ 15, Sem.readVal prog.tags mD stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (repairStep tk.maxLen c b))) := by
    intro b hb; change _ = some (Val.int .u16 (BitVec.ofNat 16 (updC c2f tk.maxLen (c2f tk.maxLen - 1) b)))
    dsimp only [updC]
    by_cases e : b = tk.maxLen
    · subst e; simp only [↓reduceIte]; exact hrdD
    · simp only [e, ↓reduceIte]
      exact (hbmD.readVal_nat_unchanged hsbB (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hc2_rd b hb)
  have hbm_2D : BlkMut mC mD stBid (fun i => 2976 ≤ i ∧ i < 3008) :=
    (((hbm2.trans hbmA).trans hbmB).trans hbmD).mono (fun i hi => by
      rcases hi with ((h1 | h2) | h3) | h4 <;> omega)
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcD_var_addSub_i32 (a := (2 * R : Nat)) (b := 2) (res := ((2 * (R - 1) : Nat) : Int))
    (Or.inr ⟨rfl, by omega⟩) rfl (by omega) (by decide) (by omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, .i32, _, rfl, rfl, by decide⟩) ?_
  dsimp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
    List.take_zero, List.map_nil, freeStack_nil]
  rw [vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := (2 * (R - 1) : Nat)) (b := 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hR_gt1 : 2 ≤ R
  · rw [cmpOrd_gt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hc'_iter : repairStep tk.maxLen c = repairIter tk.maxLen (M0 - (R - 1)) c0 := by
      rw [hc_eq, repairStep_repairIter, show M0 - R + 1 = M0 - (R - 1) by omega]
    refine ⟨by rw [show (gbLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((2 * (R - 1) : Nat) : Int)).toInt.toNat / 2 from rfl, bv32_toNat_ofInt (by omega), Nat.mul_div_cancel_left (R - 1) (by decide : 0 < 2)]; omega,
      stBid, ebBid, sblkC2, tk, maxCode, R - 1, M0, c0, repairStep tk.maxLen c,
      stVal, r_n0_2, r_bits0_2, r_xb0_2, r_f0_2, r_n2,
      .int .i32 (BitVec.ofInt IntKind.i32.bits dp), r_xb2, r_f2,
      rfl, rfl, rfl, hmc_lt, hsbC2, hsrwC2, hsszC2, hsbaC2, hr0_2, rfl,
      by omega, by omega, hM0_le,
      by rw [show (gbLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((2 * (R - 1) : Nat) : Int)).toInt.toNat / 2 from rfl, bv32_toNat_ofInt (by omega), Nat.mul_div_cancel_left (R - 1) (by decide : 0 < 2)],
      hc0_rd, hc'_iter, hkc_c', by omega, hc0', by omega,
      fun b hb1 hb2 => (repairStep_high htk_b.2.2.2.2.2.2.2.1 hb1).trans (hc_hi b hb1 hb2),
      hbm_2D, hc'_rd⟩
  · rw [cmpOrd_gt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hR_eq1 : R = 1 := by omega
    subst R
    obtain ⟨sblkD, hsbD, hmetaD, _⟩ := hbm_2D.blkRel sblkC2 hsbC2
    let blFinal := repairIter tk.maxLen M0 (blC H hm J maxCode cl)
    have hc0_eq : ∀ b ≤ 15, c0 b = blC H hm J maxCode cl b := by
      intro b hb
      have heq := (hc0_rd b hb).2.symm.trans (hbl_is b hb)
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      have hbl_b : blC H hm J maxCode cl b ≤ tk.elems := by
        by_cases hbL : b ≤ tk.maxLen
        · have := le_rs (F := blC H hm J maxCode cl) (n := tk.maxLen + 1) (i := b) (by omega); omega
        · rw [hbl_hi b (by omega) hb]; omega
      rw [bv16_tn_ofNat (by have := (hc0_rd b hb).1; omega), bv16_tn_ofNat (by omega)] at htn
      exact htn
    have hc'_eq_blFinal : ∀ b ≤ 15, repairStep tk.maxLen c b = blFinal b := by
      intro b hb
      have h1 : repairStep tk.maxLen c = repairIter tk.maxLen M0 c0 := by
        rw [hc_eq, repairStep_repairIter, show M0 - 1 + 1 = M0 by omega]
      rw [h1]
      by_cases hbL : b ≤ tk.maxLen
      · exact repairIter_congr M0 (fun j hj => hc0_eq j (by omega)) b hbL
      · rw [repairIter_high (b := b) htk_b.2.2.2.2.2.2.2.1 (by omega), hc0_eq b hb, hbl_hi b (by omega) hb]
        exact ((repairIter_high (b := b) htk_b.2.2.2.2.2.2.2.1 (by omega) M0 (blC H hm J maxCode cl)).trans
          (hbl_hi b (by omega) hb)).symm
    have hsp_iter := repairIter_spec htk_b.2.2.2.2.2.2.2.1 M0 (blC H hm J maxCode cl)
      hkc_M0 (by omega) hbl0 hcL0
    have htot_bl : rs blFinal (tk.maxLen + 1) = nLeaves H hm J maxCode := hsp_iter.2.1.trans htot
    have hblFinal_hi : ∀ b, tk.maxLen < b → b ≤ 15 → blFinal b = 0 :=
      fun b hb1 hb2 => (repairIter_high (b := b) htk_b.2.2.2.2.2.2.2.1 hb1 M0 _).trans (hbl_hi b hb1 hb2)
    have hkc15_bl : kc blFinal 15 = 2 ^ 15 :=
      kc_extend_15 htk_b.2.2.2.2.2.2.2.2.1 hsp_iter.1 hblFinal_hi
    have hbl_D : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
        Sem.readVal prog.tags mD stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFinal b))) := by
      intro b hb
      refine ⟨?_, by rw [← hc'_eq_blFinal b hb]; exact hc'_rd b hb⟩
      by_cases hbL : b ≤ tk.maxLen
      · have := le_rs (F := blFinal) (n := tk.maxLen + 1) (i := b) (by omega); omega
      · rw [hblFinal_hi b (by omega) hb]; omega
    have hl4 := genBitlen_loop4_vc (contracts := contracts) (baseEnv := baseEnv) (os := os) (r0Len := r0Len)
      (ebBid := ebBid) (stVal := stVal) (r_n0 := r_n2) (r_bits0 := .int .i32 (BitVec.ofInt IntKind.i32.bits dp))
      (r_xb0 := r_xb2) (r_f0 := r_f2)
      h hsbD (hmetaD.permEq.symm.trans hsrwC2)
      (by rw [hmetaD.sizeEq]; exact hsszC2) (by rw [hmetaD.baseAddrEq]; exact hsbaC2)
      ((hbm_mC.trans hbm_2D).mono (fun _ hoff => hoff.elim id (fun h2 => Or.inr (Or.inl h2))))
      hmc_mInit hhm_mInit hopt_mInit hstat_mInit hH_mInit hfreq_mInit
      hS hC hov_pos (by rw [← hM0_def]) hsp_iter.2.2 hblFinal_hi hsp_iter.1 hkc15_bl
      htot_bl hbl_D
      ((hbm_2D.readVal_nat_unchanged (off := 5304) hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhm_mC)
      (fun q hq1 hq2 => (hbm_2D.readVal_nat_unchanged hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hH_mC q hq1 hq2))
      (fun i hi => ⟨(hfreq_mC i hi).1, (hbm_2D.readVal_nat_unchanged hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfreq_mC i hi).2⟩)
      (fun i hi => ⟨(hlen1_rd i hi).1, (hbm_2D.readVal_nat_unchanged hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hlen1_rd i hi).2⟩)
      hlen1_iff
      (fun i hi => let ⟨dl, hdl⟩ := hdl_mC i hi; ⟨dl, (hbm_2D.readVal_nat_unchanged hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdl⟩)
      ((hbm_2D.readVal_nat_unchanged (off := 5912) hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hopt_mC)
      ((hbm_2D.readVal_nat_unchanged (off := 5920) hsbC2 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hstat_mC)
    dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop] at hl4
    exact hl4

theorem genBitlen_loop2_step {prog : Prog} {gEnv : Env} {m0 mInit mC : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblkC : Block} {tk : TreeKind}
    {hm J maxCode M0 : Nat} {H freq cl len1 : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n0 r_bits0 r_xb0 r_f0 : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbC : mC.blocks stBid = some sblkC) (hsrwC : sblkC.perm = .rw)
    (hsszC : 5968 ≤ sblkC.size) (hsbaC : sblkC.baseAddr.toNat % 8 = 0)
    (hbm_mC : BlkMut mInit mC stBid (GenBitlenModByte tk maxCode))
    (hmc_mInit : Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhm_mInit : Sem.readVal prog.tags mInit stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_mInit : Sem.readVal prog.tags mInit stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_mInit : Sem.readVal prog.tags mInit stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_mInit : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_mInit : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hS : PShape H hm J tk.elems maxCode)
    (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hov_pos : 0 < ovfC H hm J tk.elems tk.maxLen cl)
    (hM0_def : M0 = ovfC H hm J tk.elems tk.maxLen cl / 2)
    (hM0_1 : 1 ≤ M0) (hM0_le : M0 ≤ 573)
    (hkc_M0 : kc (blC H hm J maxCode cl) tk.maxLen = 2 ^ tk.maxLen + M0)
    (htot : rs (blC H hm J maxCode cl) (tk.maxLen + 1) = nLeaves H hm J maxCode)
    (hbl0 : blC H hm J maxCode cl 0 = 0)
    (hcL0 : M0 + 1 ≤ blC H hm J maxCode cl tk.maxLen)
    (hbl_hi : ∀ b, tk.maxLen < b → b ≤ 15 → blC H hm J maxCode cl b = 0)
    (hbl_is : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (blC H hm J maxCode cl b))))
    (hhm_mC : Sem.readVal prog.tags mC stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hH_mC : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_mC : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hlen1_rd : ∀ i ≤ maxCode, len1 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (len1 i))))
    (hlen1_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ len1 i)
    (hdl_mC : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hopt_mC : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len1 i + tk.extraFn i) else 0#64)
        (maxCode + 1))))
    (hstat_mC : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64)
        (maxCode + 1) else 0#64))) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
      { normal := fun s' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n0 .undef r_bits0 r_xb0 r_f0
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * M0 : Nat))),
        stack := [], mem := mC, os := os }
      ((genBitlenStmts prog).drop 16) := by
  have htk_b := tk.bounds
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hmc_lt := hS.maxc_lt
  have hnl_le := nLeaves_le hS
  have hsz_u16 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  constructor
  · refine ⟨stBid, ebBid, sblkC, tk, maxCode, M0, M0, blC H hm J maxCode cl, blC H hm J maxCode cl,
      stVal, r_n0, r_bits0, r_xb0, r_f0, r_n0, r_bits0, r_xb0, r_f0,
      rfl, rfl, rfl, hmc_lt, hsbC, hsrwC, hsszC, hsbaC, rfl, rfl,
      hM0_1, Nat.le_refl _, hM0_le,
      by rw [show (gbLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((2 * M0 : Nat) : Int)).toInt.toNat / 2 from rfl, bv32_toNat_ofInt (by omega), Nat.mul_div_cancel_left M0 (by decide : 0 < 2)],
      fun b hb => ⟨?_, hbl_is b hb⟩,
      by rw [Nat.sub_self]; rfl, hkc_M0, by omega, hbl0, hcL0, hbl_hi,
      (BlkMut.refl mC stBid).mono (fun _ hc => False.elim hc), hbl_is⟩
    by_cases hbL : b ≤ tk.maxLen
    · have := le_rs (F := blC H hm J maxCode cl) (n := tk.maxLen + 1) (i := b) (by omega); omega
    · rw [hbl_hi b (by omega) hb]; omega
  · rintro n2 s2 ⟨stBid2, ebBid2, sblkC2, tk2, maxCode2, R, M0', c0, c,
      stVal2, r_n0_2, r_bits0_2, r_xb0_2, r_f0_2, r_n2, r_bits2, r_xb2, r_f2,
      hstk2, _, hos2, hmc_lt2, hsbC2, hsrwC2, hsszC2, hsbaC2, hr0_2, hr1_2,
      hR1, hRM0, hM0'_le, hn2, hc0_rd, hc_eq, hkc_c, htot_c, hc0, hcL, hc_hi, hbm2, hc_rd⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, _, hov_eq2⟩ :=
      genBitlenRegs_inj_full (by omega) (by have := tk2.bounds; omega) hr0_2
    have hM0'_eq : M0' = M0 := by
      injection hov_eq2 with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst M0'
    rcases s2 with ⟨r2, stk2, m2r, os2⟩
    dsimp only at hstk2 hos2 hr1_2 hbm2 hc_rd; subst stk2; subst os2; subst r2; subst n2
    obtain ⟨sblk2r, hsb2r, hmeta2r, _⟩ := hbm2.blkRel sblkC2 hsbC2
    have hsrw2r : sblk2r.perm = .rw := hmeta2r.permEq.symm.trans hsrwC2
    have hssz2r : 5968 ≤ sblk2r.size := by rw [hmeta2r.sizeEq]; exact hsszC2
    have hsba2r : sblk2r.baseAddr.toNat % 8 = 0 := by rw [hmeta2r.baseAddrEq]; exact hsbaC2
    have hc_le_el : ∀ b ≤ 15, c b ≤ tk.elems := by
      intro b hb
      by_cases hbL : b ≤ tk.maxLen
      · have := le_rs (F := c) (n := tk.maxLen + 1) (i := b) (by omega); omega
      · rw [hc_hi b (by omega) hb]; omega
    have hstep_sp := repairStep_spec htk_b.2.2.2.2.2.2.2.1 hR1 hkc_c (by omega) hc0 hcL
    dsimp only at hstep_sp
    obtain ⟨hdp_1, hdp_lt, hdp_c, hkc_c', htot_c', hc0', hcL'⟩ := hstep_sp
    dsimp only
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits ((tk.maxLen : Int) - 1))) rfl rfl ⟨_, rfl⟩ ?_ ?_
    · rw [vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := tk.maxLen) (b := 1) (res := (tk.maxLen : Int) - 1)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega)
        ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
    constructor
    · refine ⟨stBid, ebBid, sblk2r, tk, maxCode, tk.maxLen - 1, 2 * R, c, stVal, r_n2, r_xb2, r_f2,
        rfl, rfl, rfl, rfl, hmc_lt, hsb2r, hssz2r, rfl,
        by rw [show ((tk.maxLen : Int) - 1) = ((tk.maxLen - 1 : Nat) : Int) by omega]; rfl,
        deepest_le c (tk.maxLen - 1), Nat.le_refl _, hdp_1, by omega,
        fun _ h1 h2 => by omega, hc_le_el,
        by rw [show (gbLoop3Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((tk.maxLen : Int) - 1)).toInt.toNat from rfl, show ((tk.maxLen : Int) - 1) = ((tk.maxLen - 1 : Nat) : Int) by omega, bv32_toNat_ofInt (by omega)], hc_rd⟩
    · rintro n3 s3 ⟨stBid3, ebBid3, sblk3, tk3, maxCode3, bits3, ovf3, c3, stVal3, r_n3, r_xb3, r_f3,
        hstk3, _, hos3, hm3_eq, hmc_lt3, hsb3, hssz3, hr0_3, hr1_3,
        hdp3_le, hbits3_le, hdp3_1, hdp3_nz, hzero_above, hc3_le, hn3, hc3_rd⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, _, _, rfl, rfl, hov3_eq⟩ :=
        genBitlenRegs_inj_full (by omega) (by have := tk3.bounds; omega) hr0_3
      rcases s3 with ⟨r3, stk3, m3r, os3⟩
      dsimp only at hstk3 hos3 hm3_eq hr1_3 hc3_rd; subst stk3; subst os3; subst m3r; subst r3; subst n3
      rw [vcExprR_binary_mk]
      refine vcExprR_arr_elem (baseOff := 2976) (el := .typedef "ush" (.int .u16)) (k := .u16) (elemSz := 2)
        rfl hsz_u16 (by decide) hsb3 (by omega) (by omega)
        (vcExprR_arrow_array h.prog_tags_eq rfl hsb3 fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (hc3_rd bits3 (by omega)) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_cmp (a := c3 bits3) (b := 0) (Or.inl rfl) rfl rfl rfl
        (u16_valIntNum (by have := hc3_le bits3 (by omega); omega))
        (by decide) (by have := hc3_le bits3 (by omega); omega) (by decide) ?_
      by_cases hcz : c3 bits3 = 0
      · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hlt_dp : deepest c3 (tk.maxLen - 1) < bits3 := by
          apply Classical.byContradiction; intro hge
          have heq : bits3 = deepest c3 (tk.maxLen - 1) := by omega
          rw [heq] at hcz; exact hdp3_nz hcz
        rw [vcStmtGen_expr_mk]
        refine vcD_var_incDec_i32 (op := .postDec) (a := bits3) (a' := (bits3 - 1 : Nat))
          rfl (by dsimp only; omega) (by omega) (by omega) ?_
        refine ⟨by rw [show (gbLoop3Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((bits3 - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
          stBid, ebBid, sblk3, tk, maxCode, bits3 - 1, ovf3, c3, stVal, r_n2, r_xb2, r_f2,
          rfl, rfl, rfl, rfl, hmc_lt, hsb3, hssz3, hr0_3, rfl, by omega, by omega, hdp3_1, hdp3_nz,
          fun j hj1 hj2 => by
            by_cases e : j = bits3
            · subst e; exact hcz
            · exact hzero_above j (by omega) hj2,
          hc3_le, by rw [show (gbLoop3Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((bits3 - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)], hc3_rd⟩
      · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        rw [← hov3_eq]
        have hc3_eq : ∀ b ≤ 15, c3 b = c b := by
          intro b hb
          have heq := (hc3_rd b hb).symm.trans (hc_rd b hb)
          injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
          rw [bv16_tn_ofNat (by have := hc3_le b hb; omega), bv16_tn_ofNat (by have := hc_le_el b hb; omega)] at htn
          exact htn
        have hbits3_eq : bits3 = deepest c (tk.maxLen - 1) := (deepest_unique hbits3_le
          (by rwa [← hc3_eq bits3 (by omega)])
          (fun j hj1 hj2 => (hc3_eq j (by omega)).symm.trans (hzero_above j hj1 hj2))).symm
        subst hbits3_eq
        have hafter := genBitlen_loop3_after_vc (contracts := contracts) (baseEnv := baseEnv) (os := os)
          (r_n0 := r_n0) (r_bits0 := r_bits0) (r_xb0 := r_xb0) (r_f0 := r_f0)
          (r_n2 := r_n2) (r_xb2 := r_xb2) (r_f2 := r_f2) (r0Len := r0Len)
          h hsbC2 hsrwC2 hsszC2 hsbaC2 hsb2r hsrw2r hssz2r hsba2r
          hbm_mC hbm2 hr0_2 hmc_mInit hhm_mInit hopt_mInit hstat_mInit hH_mInit hfreq_mInit
          hS hC hov_pos hM0_def hR1 hRM0 hM0_le hkc_M0 htot hbl0 hcL0 hbl_hi hbl_is
          hhm_mC hH_mC hfreq_mC hlen1_rd hlen1_iff hdl_mC hopt_mC hstat_mC
          hc0_rd hc_eq hc_hi hc_le_el hc_rd hdp_1 hdp_lt hdp_c hkc_c' htot_c' htot_c hcL hc0' hcL'
        dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop] at hafter
        exact hafter _

end Zlib.Proof.TreesBitlenRepair
