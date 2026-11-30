import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair

/-!
# Verification of `gen_bitlen` (`Zlib.Proof.TreesBitlen`)

Completes the full functional & memory-safety verification of `gen_bitlen`
(local declarations, Loop 0, Loop 1, post-Loop-1 dispatch to `TreesBitlenRepair`,
and `genBitlenSpec`) with zero `sorry`. Every theorem is `≤ 250` LOC.
-/

namespace Zlib.Proof.TreesBitlen

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair

set_option maxRecDepth 4096

/-! ## 1. Post-Loop-1 Dispatch (`if (overflow == 0) return;` + Loop 2 Entry) -/

private theorem u64_of_u16_bv {n : Nat} (hn : n < 65536) :
    BitVec.ofInt 64 (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u16 (BitVec.ofNat 16 n)))) =
      BitVec.ofNat 64 n := by
  rw [u16_valIntNum hn]
  unfold valIntNum
  simp only [intKind_signed_u64, Bool.false_eq_true, ↓reduceIte]
  change BitVec.ofInt 64 ↑(BitVec.ofInt 64 (n : Int)).toNat = BitVec.ofNat 64 n
  rw [bv64_ofInt_natCast, bv64_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem vcExprR_heapSize {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.paren (.binary .add
        (.binary .mul (.lit 2 .i32 .none .dec none)
          (.paren (.binary .add (.binary .add (.lit 256 .i32 .none .dec none) (.lit 1 .i32 .none .dec none))
            (.lit 29 .i32 .none .dec none))))
        (.lit 1 .i32 .none .dec none))) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk,
    vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  refine ⟨by decide, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  refine ⟨by decide, by decide, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  exact ⟨by decide, hk⟩

private theorem genBitlen_after_loop1_vc {prog : Prog} {gEnv : Env} {m0 mInit m2 mC : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk2 : Block} {tk : TreeKind}
    {hm J maxCode ovf : Nat} {H freq cl : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n r_bits r_xb r_f : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsb2 : m2.blocks stBid = some sblk2) (hsrw2 : sblk2.perm = .rw)
    (hssz2 : 5968 ≤ sblk2.size) (hsba2 : sblk2.baseAddr.toNat % 8 = 0)
    (hbm_m2 : BlkMut mInit m2 stBid (GenBitlenModByte tk maxCode))
    (hbm1 : BlkMut m2 mC stBid (GenBitlenModByte tk maxCode))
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
    (hhm_m2 : Sem.readVal prog.tags m2 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hH_m2 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_m2 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hovf_eq : ovf = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0) (HEAP_SIZE - (hm + 1)))
    (hcl_rd : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (cl (H q)))))
    (hzero_cur : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hdl_cur : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hbl_cur : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = b then 1 else 0) (HEAP_SIZE - (hm + 1))))))
    (hopt_cur : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (cl (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (HEAP_SIZE - (hm + 1)))))
    (hstat_cur : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (HEAP_SIZE - (hm + 1)) else 0#64))) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
      { normal := fun s' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => GenBitlenPost prog mInit os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := genBitlenRegs stBid ebBid tk maxCode stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits HEAP_SIZE)) r_n .undef r_bits r_xb r_f
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf)),
        stack := [], mem := mC, os := os }
      ((genBitlenStmts prog).drop 15) := by
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  obtain ⟨sblkC, hsbC, hmetaC, _⟩ := hbm1.blkRel sblk2 hsb2
  have hsrwC : sblkC.perm = .rw := hmetaC.permEq.symm.trans hsrw2
  have hsszC : 5968 ≤ sblkC.size := by rw [hmetaC.sizeEq]; exact hssz2
  have hsbaC : sblkC.baseAddr.toNat % 8 = 0 := by rw [hmetaC.baseAddrEq]; exact hsba2
  have h2J : HEAP_SIZE - (hm + 1) = 2 * J := by have := hS.hm_eq; omega
  have hovf_is : ovf = ovfC H hm J tk.elems tk.maxLen cl := by unfold ovfC; rw [← h2J]; exact hovf_eq
  have hbl_is : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (blC H hm J maxCode cl b))) := by
    intro b hb; unfold blC; rw [← h2J]; exact hbl_cur b hb
  have hbm_mC : BlkMut mInit mC stBid (GenBitlenModByte tk maxCode) :=
    (hbm_m2.trans hbm1).mono (fun _ hi => hi.elim id id)
  have hkc_cl := kraft_clamped hS hC htk_b.2.2.2.2.2.2.2.1
  rw [kraftC_eq hS hC] at hkc_cl
  have htop := blC_top hS hC htk_b.2.2.2.2.2.2.2.1
  have hbl0 := blC_zero hS hC htk_b.2.2.2.2.2.2.2.1
  have hbl_hi : ∀ b, tk.maxLen < b → b ≤ 15 → blC H hm J maxCode cl b = 0 :=
    fun b hb _ => blC_high hS hC b hb
  have htot := blC_total hS hC
  have hnl_le := nLeaves_le hS
  classical
  let len1 : Nat → Nat := fun i => if ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i then cl i else 0
  have hlen1_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) ↔ 1 ≤ len1 i := by
    intro i _; constructor
    · rintro ⟨q, hq1, hq2, hqe⟩
      have hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i := ⟨q, hq1, hq2, hqe⟩
      simp only [len1, ite_eq_left hex]
      have hstep := hC.step (q - (hm + 1)) (by have := hS.hm_eq; omega)
      rw [show hm + 1 + (q - (hm + 1)) = q by omega, hqe] at hstep
      rw [hstep]; omega
    · intro h1; apply Classical.byContradiction; intro hnot; simp only [len1, ite_eq_right hnot] at h1; omega
  have hlen1_le : ∀ i ≤ maxCode, len1 i ≤ tk.maxLen := by
    intro i _; dsimp only [len1]; split
    · rename_i hex; obtain ⟨q, hq1, hq2, hqe⟩ := hex; rw [← hqe]; exact hC.le_all hS q (by omega) hq2
    · omega
  have hlen1_rd : ∀ i ≤ maxCode, Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (len1 i))) := by
    intro i hi; dsimp only [len1]; split
    · rename_i hex; obtain ⟨q, hq1, hq2, hqe⟩ := hex; rw [← hqe]; exact hcl_rd q (by omega) hq2
    · rename_i hnot; exact hzero_cur i hi hnot
  have hopt_C_leaf : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (len1 i + tk.extraFn i) else 0#64) (maxCode + 1))) := by
    rw [h2J] at hopt_cur
    rw [hopt_cur, hS.leaf_sum64 (fun v => BitVec.ofNat 64 (freq v) * BitVec.ofNat 64 (cl v + tk.extraFn v))]
    congr 3; apply rs64_congr; intro i hi
    by_cases hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i
    · rw [ite_eq_left hex, ite_eq_left ((hlen1_iff i (by omega)).mp hex)]; simp only [len1, ite_eq_left hex]
    · rw [ite_eq_right hex, ite_eq_right (fun h1 => hex ((hlen1_iff i (by omega)).mpr h1))]
  have hstat_C_leaf : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if 1 ≤ len1 i then BitVec.ofNat 64 (freq i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) else 0#64)) := by
    rw [h2J] at hstat_cur; rw [hstat_cur]
    cases hhs : tk.hasStatic
    · simp
    · simp only [↓reduceIte]
      rw [hS.leaf_sum64 (fun v => BitVec.ofNat 64 (freq v) * BitVec.ofNat 64 (tk.staticLenFn v + tk.extraFn v))]
      congr 3; apply rs64_congr; intro i hi
      by_cases hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i
      · rw [ite_eq_left hex, ite_eq_left ((hlen1_iff i (by omega)).mp hex)]
      · rw [ite_eq_right hex, ite_eq_right (fun h1 => hex ((hlen1_iff i (by omega)).mpr h1))]
  have hovf_le573 : ovf ≤ 573 := by
    rw [hovf_eq]; have := rs_le (n := HEAP_SIZE - (hm + 1))
      (F := fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0)
      (G := fun _ => 1) (fun _ _ => by split <;> omega)
    rw [rs_const] at this; omega
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := ovf) (b := 0) (Or.inl rfl) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hov0 : ovf = 0
  · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_returnStmt_none_mk]
    refine ⟨rfl, ?_⟩
    dsimp only [SymState.exitFn, List.map, Mem.freeStack]
    have hovC0 : ovfC H hm J tk.elems tk.maxLen cl = 0 := by omega
    have hkc_eq : kc (blC H hm J maxCode cl) tk.maxLen = 2 ^ tk.maxLen := by
      rw [hovC0, Nat.add_zero, Nat.pow_succ] at hkc_cl; omega
    have hkc15 : kc (blC H hm J maxCode cl) 15 = 2 ^ 15 :=
      kc_extend_15 htk_b.2.2.2.2.2.2.2.2.1 hkc_eq hbl_hi
    have hcnt_0 : ∀ b, 1 ≤ b → b ≤ 15 → countBefore len1 b (maxCode + 1) = blC H hm J maxCode cl b := by
      intro b hb1 _
      rw [countBefore_eq_rs]
      have h1 := hS.leaf_sum (fun v => ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v) (fun _ _ => Iff.rfl)
        (fun v => if cl v = b then 1 else 0)
      have h2 : rs (fun i => if len1 i = b then 1 else 0) (maxCode + 1) =
          rs (fun v => if ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = v then (if cl v = b then 1 else 0) else 0) (maxCode + 1) := by
        apply rs_congr; intro i _
        by_cases hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i
        · simp only [len1, ite_eq_left hex]
        · simp only [len1, ite_eq_right hex, show ¬ (0 = b) by omega, ↓reduceIte]
      rw [h2, ← h1]; unfold blC; apply rs_congr; intro i _
      by_cases hl : H (hm + 1 + i) ≤ maxCode
      · by_cases he : cl (H (hm + 1 + i)) = b
        · rw [ite_eq_left hl, ite_eq_left he, ite_eq_left ⟨hl, he⟩]
        · rw [ite_eq_left hl, ite_eq_right he, ite_eq_right (fun hc => he hc.2)]
      · rw [ite_eq_right hl, ite_eq_right (fun hc => hl hc.1)]
    refine ⟨rfl, rfl, stBid, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
      cl, blC H hm J maxCode cl, len1, rfl,
      hmc_mInit, hhm_mInit, hopt_mInit, hstat_mInit, hH_mInit, hfreq_mInit,
      hS, hC, by rw [hovC0]; rfl, hbm_mC, hbl0, hbl_hi, hkc_eq, hkc15,
      fun b hb => ⟨?_, hbl_is b hb⟩,
      fun i hi => ⟨hlen1_le i hi, hlen1_rd i hi⟩, hlen1_iff, hdl_cur, hcnt_0,
      fun _ i _ hex => by simp only [len1, ite_eq_left hex],
      fun hpos => by omega, hopt_C_leaf, hstat_C_leaf⟩
    by_cases hbL : b ≤ tk.maxLen
    · have := le_rs (F := fun x => blC H hm J maxCode cl x) (n := tk.maxLen + 1) (i := b) (by omega); omega
    · rw [hbl_hi b (by omega) hb]; omega
  · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hov_pos : 0 < ovfC H hm J tk.elems tk.maxLen cl := by omega
    have hex_pos := exactC_pos hS hC htk_b.2.2.2.2.2.2.2.1 hov_pos
    let M0 : Nat := ovfC H hm J tk.elems tk.maxLen cl / 2
    have h2M0 : 2 * M0 = ovf := by omega
    have hkc_M0 : kc (blC H hm J maxCode cl) tk.maxLen = 2 ^ tk.maxLen + M0 := by
      rw [Nat.pow_succ] at hkc_cl; omega
    have hhm_mC : Sem.readVal prog.tags mC stBid 5304 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) :=
      (hbm1.readVal_nat_unchanged (off := 5304) hsb2 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hhm_m2
    have hH_mC : ∀ q, hm ≤ q → q < HEAP_SIZE →
        Sem.readVal prog.tags mC stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))) := fun q hq1 hq2 =>
      (hbm1.readVal_nat_unchanged hsb2 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hH_m2 q hq1 hq2)
    have hfreq_mC : ∀ i ≤ maxCode, freq i < 65536 ∧
        Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq i))) := fun i hi =>
      ⟨(hfreq_m2 i hi).1, (hbm1.readVal_nat_unchanged hsb2 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hfreq_m2 i hi).2⟩
    rw [← h2M0]
    have h2 := genBitlen_loop2_step (contracts := contracts) (baseEnv := baseEnv) (os := os) (r0Len := r0Len)
      (ebBid := ebBid) (stVal := stVal) (r_n0 := r_n) (r_bits0 := r_bits) (r_xb0 := r_xb) (r_f0 := r_f)
      h hsbC hsrwC hsszC hsbaC hbm_mC
      hmc_mInit hhm_mInit hopt_mInit hstat_mInit hH_mInit hfreq_mInit
      hS hC hov_pos rfl (by omega) (by omega) hkc_M0 htot hbl0 (by omega) hbl_hi hbl_is
      hhm_mC hH_mC hfreq_mC (fun i hi => ⟨hlen1_le i hi, hlen1_rd i hi⟩) hlen1_iff hdl_cur
      hopt_C_leaf hstat_C_leaf
    dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop] at h2
    exact h2

/-! ## 2. Loop 1 Body (`for (h = s->heap_max + 1; h < HEAP_SIZE; h++)`) -/

/-- Tail of Loop 1 leaf branch: `f = tree[n].Freq; s->opt_len += ...; if (stree) s->static_len += ...; h++`. -/
private theorem genBitlen_loop1_freq_vc {prog : Prog} {gEnv : Env} {m0 m2 mC mD mE : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk2 sblkC sblkD sblkE : Block} {tk : TreeKind}
    {hm J maxCode hVal ovf' : Nat} {H freq cl : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_f : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hst_ptr_or_null : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hsb2 : m2.blocks stBid = some sblk2) (hsrw2 : sblk2.perm = .rw)
    (hssz2 : 5968 ≤ sblk2.size) (hsba2 : sblk2.baseAddr.toNat % 8 = 0)
    (hsbC : mC.blocks stBid = some sblkC) (hsrwC : sblkC.perm = .rw)
    (hsszC : 5968 ≤ sblkC.size) (hsbaC : sblkC.baseAddr.toNat % 8 = 0)
    (hsbD : mD.blocks stBid = some sblkD) (hmetaD : BlockMetaEq sblkC sblkD)
    (hsbE : mE.blocks stBid = some sblkE) (hmetaE : BlockMetaEq sblkD sblkE)
    (hst_m2 : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m2.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags m2 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (heb_m2 : ∃ ebblk, m2.blocks ebBid = some ebblk ∧ ebblk.perm = .ro ∧ 4 * (tk.elems - tk.extraBase) ≤ ebblk.size ∧
      ∀ j < tk.elems - tk.extraBase,
        Sem.readVal prog.tags m2 ebBid (Int64.ofNat (4 * j)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int))))
    (hS : PShape H hm J tk.elems maxCode) (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hhm_m2 : Sem.readVal prog.tags m2 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_m2 : Sem.readVal prog.tags m2 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_m2 : Sem.readVal prog.tags m2 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_m2 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_m2 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hfreq_cur : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hh1 : hm + 1 ≤ hVal) (hhlt : hVal < HEAP_SIZE)
    (hle_mc : H hVal ≤ maxCode) (hcl_le_ml : cl (H hVal) ≤ tk.maxLen)
    (hovf'_le : ovf' ≤ 574)
    (hovf'_eq : ovf' = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0) (hVal + 1 - (hm + 1)))
    (hbm_mD : BlkMut m2 mD stBid (GenBitlenModByte tk maxCode))
    (hbm_len : BlkMut mC mD stBid (fun off => tk.treeOff + 4 * H hVal + 2 ≤ off ∧ off < tk.treeOff + 4 * H hVal + 4))
    (hbm_bl : BlkMut mD mE stBid (fun off => 2976 + 2 * cl (H hVal) ≤ off ∧ off < 2976 + 2 * cl (H hVal) + 2))
    (hrd_bl : Sem.readVal prog.tags mE stBid (Int64.ofNat (2976 + 2 * cl (H hVal))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16
        (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = cl (H hVal) then 1 else 0) (hVal - (hm + 1)) + 1))))
    (hcl_rd_D : ∀ q, hm ≤ q → q < hVal + 1 →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (cl (H q)))))
    (hdad_cur_D : ∀ q, hVal + 1 ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_cur_D : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 0#16))
    (hdl_cur_D : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hbl_cur_D : ∀ b ≤ 15, Sem.readVal prog.tags mD stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = b then 1 else 0) (hVal - (hm + 1))))))
    (hopt_cur_D : Sem.readVal prog.tags mD stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (cl (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)))))
    (hstat_cur_D : Sem.readVal prog.tags mD stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)) else 0#64))) :
    match annStmtAt (genBitlenStmts prog) 14 with
    | .forLoop _ _ (some step1) (.block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: freqStmts)) inv1 meas1 =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let s0_1 : SymState := {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat))) .undef .undef (.int .i32 0),
        stack := [], mem := m2, os := os }
      let postStep := fun s'' : SymState =>
        vcExprDiscard prog zlibPointerConfig contracts baseEnv (s''.exitBlock s0_1.regs.length s0_1.stack.length) [] [] step1
          fun s3 _ _ => if true then meas1 s3 < HEAP_SIZE - hVal ∧ inv1 s0_1 (meas1 s3) s3 else inv1 s0_1 0 s3
      vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postStep, onBreak := ob, onContinue := postStep,
          onReturn := oret, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (cl (H hVal))))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.extraFn (H hVal)))) r_f
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf')),
          stack := [], mem := mE, os := os }
        freqStmts
    | _ => True := by
  have _ := hovf'_le
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_ctc : sizeofTy prog.tags ctDataConstTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hxb_le : tk.extraFn (H hVal) ≤ 13 := tk.extra_le (by omega)
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  intro ob oret og
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hfreq_E : Sem.readVal prog.tags mE stBid (Int64.ofNat (tk.treeOff + 4 * H hVal)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (freq (H hVal)))) :=
    ((hbm_len.trans hbm_bl).readVal_nat_unchanged hsbC (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans (hfreq_cur (H hVal) hle_mc).2
  refine vcD_var_assign_eq (cv := .int .u16 (BitVec.ofNat 16 (freq (H hVal)))) rfl rfl ⟨_, rfl⟩ ?_ ?_
  · refine TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsbE
      (by rw [hmetaE.sizeEq, hmetaD.sizeEq]; omega) (by omega)
      (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      hfreq_E ⟨rfl, rfl, rfl, vcCast_int_pure rfl
        (u16_to_u16_cast_eq (hfreq_cur (H hVal) hle_mc).1)⟩
  dsimp only
  have hrs_f_eq : (genBitlenRegs stBid ebBid tk maxCode stVal
      (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) .undef
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (cl (H hVal))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.extraFn (H hVal)))) r_f
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf'))).set "f"
      (.int .u16 (BitVec.ofNat 16 (freq (H hVal)))) (.typedef "ush" (.int .u16)) =
    genBitlenRegs stBid ebBid tk maxCode stVal
      (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) .undef
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (cl (H hVal))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.extraFn (H hVal))))
      (.int .u16 (BitVec.ofNat 16 (freq (H hVal))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf')) := rfl
  rw [hrs_f_eq]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hopt_E : Sem.readVal prog.tags mE stBid 5912 (.int .u64) = _ :=
    (hbm_bl.readVal_nat_unchanged (off := 5912) hsbD (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hopt_cur_D
  refine vcD_stField_addSub_u64
    (delta := BitVec.ofNat 64 (freq (H hVal)) * BitVec.ofNat 64 (cl (H hVal) + tk.extraFn (H hVal)))
    h.prog_tags_eq (Or.inl ⟨rfl, rfl⟩) rfl hsbE
    (hmetaE.permEq.symm.trans (hmetaD.permEq.symm.trans hsrwC))
    (by rw [hmetaE.sizeEq, hmetaD.sizeEq]; exact hsszC)
    (by rw [hmetaE.baseAddrEq, hmetaD.baseAddrEq]; exact hsbaC)
    fd_opt_len rfl rfl (by decide) (by decide) hopt_E ?_ ?_
  · rw [vcExprR_binary_mk, vcExprR_cast_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcCast_int_pure rfl ?_
    rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_arith (a := cl (H hVal)) (b := tk.extraFn (H hVal))
      (res := (cl (H hVal) + tk.extraFn (H hVal) : Nat)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
      (by omega) (by omega) (by omega) ?_
    refine vcCast_int_pure rfl ?_
    refine vcBin_u64_arith (v1 := BitVec.ofNat 64 (freq (H hVal)))
      (v2 := BitVec.ofNat 64 (cl (H hVal) + tk.extraFn (H hVal)))
      (res := BitVec.ofNat 64 (freq (H hVal)) * BitVec.ofNat 64 (cl (H hVal) + tk.extraFn (H hVal)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl rfl rfl
      (u64_of_u16_bv (hfreq_cur (H hVal) hle_mc).1)
      (u32_of_i32_to_u64_bv (by omega))
      ⟨rfl, rfl, rfl, rfl, .u64, _, rfl, rfl, bv64_ofInt_valIntNum _⟩
  intro mF hbm_opt hrd_opt
  dsimp only
  obtain ⟨sblkF, hsbF, hmetaF, _⟩ := hbm_opt.blkRel sblkE hsbE
  have hfinish_step : ∀ mG,
      BlkMut mF mG stBid (fun i => 5920 ≤ i ∧ i < 5928) →
      Sem.readVal prog.tags mG stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal + 1 - (hm + 1)) else 0#64)) →
      vcExprDiscard prog zlibPointerConfig contracts baseEnv
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (cl (H hVal))))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.extraFn (H hVal))))
            (.int .u16 (BitVec.ofNat 16 (freq (H hVal))))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf')),
          stack := [], mem := mG, os := os } [] [] (.incDec .postInc (.var "h"))
        fun s3 _ _ =>
          (gbLoop1Ann prog).meas s3 < HEAP_SIZE - hVal ∧
          (gbLoop1Ann prog).inv
            { regs := genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
                (.int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat))) .undef .undef (.int .i32 0),
              stack := [], mem := m2, os := os }
            ((gbLoop1Ann prog).meas s3) s3 := by
    intro mG hbm_st hrd_st
    refine vcD_var_incDec_i32 (op := .postInc) (a := hVal) (a' := (hVal + 1 : Nat))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only
    have hbm_DG : BlkMut mD mG stBid (fun i => (2976 ≤ i ∧ i < 3008) ∨ (5912 ≤ i ∧ i < 5920) ∨ (5920 ≤ i ∧ i < 5928)) :=
      ((hbm_bl.trans hbm_opt).trans hbm_st).mono (fun _ hi => by
        rcases hi with (h1 | h2) | h3
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3))
    have hbm_EG : BlkMut mE mG stBid (fun i => (5912 ≤ i ∧ i < 5920) ∨ (5920 ≤ i ∧ i < 5928)) :=
      hbm_opt.trans hbm_st
    have hbm_all : BlkMut m2 mG stBid (GenBitlenModByte tk maxCode) :=
      (hbm_mD.trans hbm_DG).mono (fun _ hi => by
        rcases hi with h1 | (h2 | h3 | h4)
        · exact h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4)))
    refine ⟨by rw [show (gbLoop1Ann prog).meas _ = HEAP_SIZE - (BitVec.ofInt IntKind.i32.bits ((hVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
      stBid, ebBid, sblk2, tk, hm, J, maxCode, hVal + 1, ovf', H, freq, cl, optLen0, staticLen0,
      stVal, _, _, _, _, rfl, rfl, rfl, hsb2, hsrw2, hssz2, hsba2, hst_m2, heb_m2, hS, hC,
      hhm_m2, hopt_m2, hstat_m2, hH_m2, hfreq_m2,
      by omega, by omega, by rw [show (gbLoop1Ann prog).meas _ = HEAP_SIZE - (BitVec.ofInt IntKind.i32.bits ((hVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      rfl, rfl, hovf'_eq, hbm_all,
      fun q hq1 hq2 => by
        have hq_cap := hS.lt_treeCap hq1 (by omega)
        exact (hbm_DG.readVal_nat_unchanged hsbD (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hcl_rd_D q hq1 hq2),
      fun q hq1 hq2 => by
        have hq_cap := hS.lt_treeCap (by omega) hq2
        exact (hbm_DG.readVal_nat_unchanged hsbD (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hdad_cur_D q hq1 hq2),
      fun i hi hnot => (hbm_DG.readVal_nat_unchanged hsbD (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hzero_cur_D i hi hnot),
      fun i hi => let ⟨dl, hdl⟩ := hdl_cur_D i hi; ⟨dl, (hbm_DG.readVal_nat_unchanged hsbD (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hdl⟩,
      ?_, ?_, hrd_st⟩
    · intro b hb
      rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs_succ,
        show hm + 1 + (hVal - (hm + 1)) = hVal by omega]
      by_cases e : b = cl (H hVal)
      · subst e
        have hi1 : H hVal ≤ maxCode ∧ cl (H hVal) = cl (H hVal) := ⟨hle_mc, rfl⟩
        rw [ite_eq_left hi1]
        exact (hbm_EG.readVal_nat_unchanged hsbE (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hrd_bl
      · have hi2 : ¬ (H hVal ≤ maxCode ∧ cl (H hVal) = b) := fun hc => e hc.2.symm
        rw [ite_eq_right hi2, Nat.add_zero]
        exact (hbm_EG.readVal_nat_unchanged hsbE (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans
          ((hbm_bl.readVal_nat_unchanged hsbD (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_cur_D b hb))
    · rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs64_succ,
        show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ite_eq_left hle_mc, ← BitVec.add_assoc]
      exact (hbm_st.readVal_nat_unchanged (off := 5912) hsbF (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hrd_opt
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine vcR_var rfl (by decide) (by rcases hst_ptr_or_null with rfl | ⟨_, _, rfl⟩ <;> exact Val.noConfusion) ?_
  dsimp only [vcBranch, vcTruthy]
  cases hhs : tk.hasStatic
  · rw [hhs] at hst_m2; subst hst_m2; dsimp only [vcTruthy]
    refine ⟨fun hc => False.elim hc, fun _ => ?_⟩
    dsimp only [genBitlenRegs, SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
      List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have hst_F : Sem.readVal prog.tags mF stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal + 1 - (hm + 1)) else 0#64)) := by
      have h0 := ((hbm_bl.trans hbm_opt).readVal_nat_unchanged (off := 5920) hsbD (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hstat_cur_D
      have heq0 : (if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal - (hm + 1)) else 0#64) =
        (if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal + 1 - (hm + 1)) else 0#64) := by
        simp only [hhs, Bool.false_eq_true, ↓reduceIte]
      exact heq0 ▸ h0
    have hf := hfinish_step mF ((BlkMut.refl mF stBid).mono (fun _ hc => False.elim hc)) hst_F
    dsimp only [genBitlenRegs] at hf
    exact hf
  · rw [hhs] at hst_m2; rcases hst_m2 with ⟨stB, stBlk, rfl, hstb2, hst_ro2, hst_sz2, hst_rd2⟩
    dsimp only [vcTruthy]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc trivial)⟩
    have hbm_2F : BlkMut m2 mF stBid (GenBitlenModByte tk maxCode) :=
      ((hbm_mD.trans hbm_bl).trans hbm_opt).mono (fun _ hi => by
        rcases hi with (h1 | h2) | h3
        · exact h1
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h3)))
    have hne_st : stB ≠ stBid := fun heq => by
      subst heq; rw [hsb2, Option.some.injEq] at hstb2; subst hstb2; rw [hsrw2] at hst_ro2; cases hst_ro2
    have hstbF : mF.blocks stB = some stBlk := (hbm_2F.otherEq stB hne_st).trans hstb2
    have hst_rdF : Sem.readVal prog.tags mF stB (Int64.ofNat (4 * H hVal + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn (H hVal)))) :=
      (readVal_eq_of_blocks_eq prog.tags (hbm_2F.otherEq stB hne_st) _ _).trans (hst_rd2 (H hVal) (by omega))
    have hstat_F : Sem.readVal prog.tags mF stBid 5920 (.int .u64) = _ :=
      ((hbm_bl.trans hbm_opt).readVal_nat_unchanged (off := 5920) hsbD (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans hstat_cur_D
    rw [vcStmtGen_expr_mk]
    refine vcD_stField_addSub_u64
      (delta := BitVec.ofNat 64 (freq (H hVal)) * BitVec.ofNat 64 (tk.staticLenFn (H hVal) + tk.extraFn (H hVal)))
      h.prog_tags_eq (Or.inl ⟨rfl, rfl⟩) rfl hsbF
      (hmetaF.permEq.symm.trans (hmetaE.permEq.symm.trans (hmetaD.permEq.symm.trans hsrwC)))
      (by rw [hmetaF.sizeEq, hmetaE.sizeEq, hmetaD.sizeEq]; exact hsszC)
      (by rw [hmetaF.baseAddrEq, hmetaE.baseAddrEq, hmetaD.baseAddrEq]; exact hsbaC)
      fd_static_len rfl rfl (by decide) (by decide) hstat_F ?_ ?_
    · rw [vcExprR_binary_mk, vcExprR_cast_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcCast_int_pure rfl ?_
      rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
      refine TreesBuild.vcExprR_ctData_read (baseOff := 0) (idx := H hVal) (el := ctDataConstTy) h.prog_tags_eq rfl hsz_ctc hstbF (by omega)
        (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (by simpa [Nat.zero_add] using hst_rdF) ?_
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      have hstl_le : tk.staticLenFn (H hVal) ≤ 9 := tk.staticLen_le (by omega)
      refine vcBin_i32_arith (a := tk.staticLenFn (H hVal)) (b := tk.extraFn (H hVal))
        (res := (tk.staticLenFn (H hVal) + tk.extraFn (H hVal) : Nat)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (u16_valIntNum (by omega)) (bv32_valIntNum (by omega) (by omega))
        (by omega) (by omega) (by omega) ?_
      refine vcCast_int_pure rfl ?_
      refine vcBin_u64_arith (v1 := BitVec.ofNat 64 (freq (H hVal)))
        (v2 := BitVec.ofNat 64 (tk.staticLenFn (H hVal) + tk.extraFn (H hVal)))
        (res := BitVec.ofNat 64 (freq (H hVal)) * BitVec.ofNat 64 (tk.staticLenFn (H hVal) + tk.extraFn (H hVal)))
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl rfl rfl
        (u64_of_u16_bv (hfreq_cur (H hVal) hle_mc).1)
        (u32_of_i32_to_u64_bv (by omega))
        ⟨rfl, rfl, rfl, rfl, .u64, _, rfl, rfl, bv64_ofInt_valIntNum _⟩
    intro mG hbm_st hrd_st
    dsimp only [genBitlenRegs, SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
      List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have heq_st : (staticLen0 + if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal - (hm + 1)) else 0#64) +
        BitVec.ofNat 64 (freq (H hVal)) * BitVec.ofNat 64 (tk.staticLenFn (H hVal) + tk.extraFn (H hVal)) =
      (staticLen0 + if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal + 1 - (hm + 1)) else 0#64) := by
      simp only [hhs, ↓reduceIte]
      rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs64_succ,
        show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ite_eq_left hle_mc, ← BitVec.add_assoc]
    have hf := hfinish_step mG hbm_st (heq_st ▸ hrd_st)
    dsimp only [genBitlenRegs] at hf
    exact hf

/-- Post-clamp statements of Loop 1: `tree[n].Len = (ush)bits; if (n > max_code) continue; bl_count[bits]++; xbits = ...`. -/
private theorem genBitlen_loop1_after_clamp_vc {prog : Prog} {gEnv : Env} {m0 m2 mC : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk2 sblkC : Block} {tk : TreeKind}
    {hm J maxCode hVal ovf' : Nat} {H freq cl : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_xbits r_f : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hst_ptr_or_null : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hsb2 : m2.blocks stBid = some sblk2) (hsrw2 : sblk2.perm = .rw)
    (hssz2 : 5968 ≤ sblk2.size) (hsba2 : sblk2.baseAddr.toNat % 8 = 0)
    (hsbC : mC.blocks stBid = some sblkC) (hsrwC : sblkC.perm = .rw)
    (hsszC : 5968 ≤ sblkC.size) (hsbaC : sblkC.baseAddr.toNat % 8 = 0)
    (hst_m2 : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m2.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags m2 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (heb_m2 : ∃ ebblk, m2.blocks ebBid = some ebblk ∧ ebblk.perm = .ro ∧ 4 * (tk.elems - tk.extraBase) ≤ ebblk.size ∧
      ∀ j < tk.elems - tk.extraBase,
        Sem.readVal prog.tags m2 ebBid (Int64.ofNat (4 * j)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int))))
    (hS : PShape H hm J tk.elems maxCode) (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hhm_m2 : Sem.readVal prog.tags m2 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_m2 : Sem.readVal prog.tags m2 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_m2 : Sem.readVal prog.tags m2 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_m2 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_m2 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hfreq_cur : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hh1 : hm + 1 ≤ hVal) (hhlt : hVal < HEAP_SIZE)
    (hnode_cur : H hVal < tk.treeCap) (hcl_le_ml : cl (H hVal) ≤ tk.maxLen)
    (hovf'_le : ovf' ≤ 574)
    (hovf'_eq : ovf' = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0) (hVal + 1 - (hm + 1)))
    (hbm1 : BlkMut m2 mC stBid (GenBitlenModByte tk maxCode))
    (hcl_rd : ∀ q, hm ≤ q → q < hVal →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (cl (H q)))))
    (hdad_cur : ∀ q, hVal ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_cur : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hdl_cur : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hbl_cur : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = b then 1 else 0) (hVal - (hm + 1))))))
    (hopt_cur : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (cl (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)))))
    (hstat_cur : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)) else 0#64))) :
    match annStmtAt (genBitlenStmts prog) 14 with
    | .forLoop _ _ (some step1) (.block (_ :: _ :: _ :: afterClampStmts)) inv1 meas1 =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let s0_1 : SymState := {
        regs := genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat))) .undef .undef (.int .i32 0),
        stack := [], mem := m2, os := os }
      let postStep := fun s'' : SymState =>
        vcExprDiscard prog zlibPointerConfig contracts baseEnv (s''.exitBlock s0_1.regs.length s0_1.stack.length) [] [] step1
          fun s3 _ _ => if true then meas1 s3 < HEAP_SIZE - hVal ∧ inv1 s0_1 (meas1 s3) s3 else inv1 s0_1 0 s3
      vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postStep, onBreak := ob, onContinue := postStep,
          onReturn := oret, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (cl (H hVal)))) r_xbits r_f
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf')),
          stack := [], mem := mC, os := os }
        afterClampStmts
    | _ => True := by
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_ci32 : sizeofTy prog.tags (.const_ (.typedef "intf" (.int .i32))) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .i32
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  intro ob oret og
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_ctData_write_eq h.prog_tags_eq rfl hsz_ct hsbC hsrwC (by omega) htk_b.2.2.2.1
    (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (by
      rw [vcExprR_cast_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      exact vcCast_int_pure rfl ⟨rfl, rfl, rfl, castVal_ush_of_i32 _ (by omega)⟩) ?_
  intro mD hbm_len hrd_len
  dsimp only
  have hk_cur : H hVal ≤ maxCode ∨ tk.elems ≤ H hVal := (hS.kind hVal (by omega) hhlt).imp id And.left
  have hbm_mD : BlkMut m2 mD stBid (GenBitlenModByte tk maxCode) :=
    (hbm1.trans hbm_len).mono (fun _ hi => hi.elim id (fun h2 => Or.inl ⟨H hVal, hnode_cur, hk_cur, h2⟩))
  have hcl_rd_D : ∀ q, hm ≤ q → q < hVal + 1 →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (cl (H q)))) := by
    intro q hq1 hq2
    by_cases e : q = hVal
    · subst e; exact hrd_len
    · have hne : H q ≠ H hVal := fun heq => by have := hS.inj q hVal hq1 (by omega) (by omega) hhlt heq; omega
      exact (hbm_len.readVal_nat_unchanged hsbC (by have := hS.lt_treeCap hq1 (by omega); omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hcl_rd q hq1 (by omega))
  have hdad_cur_D : ∀ q, hVal + 1 ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))) := by
    intro q hq1 hq2
    have hne : H q ≠ H hVal := fun heq => by have := hS.inj q hVal (by omega) hq2 (by omega) hhlt heq; omega
    exact (hbm_len.readVal_nat_unchanged hsbC (by have := hS.lt_treeCap (by omega) hq2; omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdad_cur q (by omega) hq2)
  have hzero_cur_D : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 0#16) := by
    intro i hi hnot
    have hne : i ≠ H hVal := fun heq => hnot ⟨hVal, by omega, hhlt, heq.symm⟩
    exact (hbm_len.readVal_nat_unchanged hsbC (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hzero_cur i hi hnot)
  have hdl_cur_D : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) := by
    intro i hi
    by_cases e : i = H hVal
    · subst e; exact ⟨_, hrd_len⟩
    · obtain ⟨dl, hdl⟩ := hdl_cur i hi
      exact ⟨dl, (hbm_len.readVal_nat_unchanged hsbC (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdl⟩
  have hbl_cur_D : ∀ b ≤ 15, Sem.readVal prog.tags mD stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) = _ :=
    fun b hb => (hbm_len.readVal_nat_unchanged hsbC (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_cur b hb)
  have hopt_cur_D : Sem.readVal prog.tags mD stBid 5912 (.int .u64) = _ :=
    (hbm_len.readVal_nat_unchanged (off := 5912) hsbC (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hopt_cur
  have hstat_cur_D : Sem.readVal prog.tags mD stBid 5920 (.int .u64) = _ :=
    (hbm_len.readVal_nat_unchanged (off := 5920) hsbC (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hstat_cur
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcBin_i32_cmp (a := H hVal) (b := maxCode) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
    (by omega) (by omega) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hgt : maxCode < H hVal
  · rw [cmpOrd_gt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_continueStmt_mk]
    dsimp only [genBitlenRegs, SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
      List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine vcD_var_incDec_i32 (op := .postInc) (a := hVal) (a' := (hVal + 1 : Nat))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only
    have hnot_le : ¬ H hVal ≤ maxCode := by omega
    refine ⟨by rw [show (gbLoop1Ann prog).meas _ = HEAP_SIZE - (BitVec.ofInt IntKind.i32.bits ((hVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
      stBid, ebBid, sblk2, tk, hm, J, maxCode, hVal + 1, ovf', H, freq, cl, optLen0, staticLen0,
      stVal, _, _, _, _, rfl, rfl, rfl, hsb2, hsrw2, hssz2, hsba2, hst_m2, heb_m2, hS, hC,
      hhm_m2, hopt_m2, hstat_m2, hH_m2, hfreq_m2,
      by omega, by omega, by rw [show (gbLoop1Ann prog).meas _ = HEAP_SIZE - (BitVec.ofInt IntKind.i32.bits ((hVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
      rfl, rfl, hovf'_eq, hbm_mD, hcl_rd_D, hdad_cur_D, hzero_cur_D, hdl_cur_D, ?_, ?_, ?_⟩
    · intro b hb
      have hnot_and : ¬ (H hVal ≤ maxCode ∧ cl (H hVal) = b) := fun hc => hnot_le hc.1
      rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs_succ,
        show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ite_eq_right hnot_and, Nat.add_zero]
      exact hbl_cur_D b hb
    · rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs64_succ,
        show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ite_eq_right hnot_le, BitVec.add_zero]
      exact hopt_cur_D
    · have heq_st : (if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal - (hm + 1)) else 0#64) =
        (if tk.hasStatic then rs64 (fun i =>
          if H (hm + 1 + i) ≤ maxCode then
            BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
          else 0#64) (hVal + 1 - (hm + 1)) else 0#64) := by
        rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs64_succ,
          show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ite_eq_right hnot_le, BitVec.add_zero]
      exact heq_st ▸ hstat_cur_D
  · rw [cmpOrd_gt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hle_mc : H hVal ≤ maxCode := by omega
    obtain ⟨sblkD, hsbD, hmetaD, _⟩ := hbm_len.blkRel sblkC hsbC
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    have hbl_lt : rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = cl (H hVal) then 1 else 0)
        (hVal - (hm + 1)) < 573 := by
      have := rs_le (n := hVal - (hm + 1))
        (F := fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = cl (H hVal) then 1 else 0)
        (G := fun _ => 1) (fun _ _ => by split <;> omega)
      rw [rs_const] at this; omega
    refine vcD_arr_incDec_u16 (baseOff := 2976) (op := .postInc) (el := .typedef "ush" (.int .u16))
      (idx := cl (H hVal))
      (oldV := rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = cl (H hVal) then 1 else 0) (hVal - (hm + 1)))
      (newV := rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = cl (H hVal) then 1 else 0) (hVal - (hm + 1)) + 1)
      rfl rfl hsbD (hmetaD.permEq.symm.trans hsrwC) (by rw [hmetaD.baseAddrEq]; omega) (by omega)
      (by rw [hmetaD.sizeEq]; omega) (by omega) (by omega) (by omega) (by dsimp only; omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbD fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (hbl_cur_D (cl (H hVal)) (by omega)) ?_
    intro mE hbm_bl hrd_bl; dsimp only at *
    obtain ⟨sblkE, hsbE, hmetaE, _⟩ := hbm_bl.blkRel sblkD hsbD
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_var_assign_eq (cv := .int .i32 0) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl (by decide)⟩) ?_
    dsimp only
    have hxb_cont := genBitlen_loop1_freq_vc (contracts := contracts) (baseEnv := baseEnv) (os := os)
      (ebBid := ebBid) (r_f := r_f) h hst_ptr_or_null hsb2 hsrw2 hssz2 hsba2 hsbC hsrwC hsszC hsbaC
      hsbD hmetaD hsbE hmetaE hst_m2 heb_m2 hS hC hhm_m2 hopt_m2 hstat_m2 hH_m2 hfreq_m2 hfreq_cur
      hh1 hhlt hle_mc hcl_le_ml hovf'_le hovf'_eq hbm_mD hbm_len hbm_bl hrd_bl
      hcl_rd_D hdad_cur_D hzero_cur_D hdl_cur_D hbl_cur_D hopt_cur_D hstat_cur_D
    dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
      annotateCStmtListAux, annotateCStmtAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt] at hxb_cont
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := H hVal) (b := tk.extraBase) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
      (by omega) (by omega) ?_
    dsimp only [vcBranch, vcTruthy]
    by_cases hge_b : tk.extraBase ≤ H hVal
    · rw [cmpOrd_ge_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rcases heb_m2 with ⟨ebblk2, heb2, heb_ro2, heb_sz2, heb_rd2⟩
      have hbm_2E : BlkMut m2 mE stBid (GenBitlenModByte tk maxCode) :=
        (hbm_mD.trans hbm_bl).mono (fun _ hi => hi.elim id (fun _ => Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hne_eb : ebBid ≠ stBid := fun heq => by
        subst heq; rw [hsb2, Option.some.injEq] at heb2; subst heb2; rw [hsrw2] at heb_ro2; cases heb_ro2
      rw [vcStmtGen_expr_mk]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (tk.extraFn (H hVal)))) rfl rfl ⟨_, rfl⟩ ?_ ?_
      · refine vcExprR_arr_elem (baseOff := 0) (idx := H hVal - tk.extraBase) (el := .const_ (.typedef "intf" (.int .i32))) (k := .i32) (elemSz := 4)
          rfl hsz_ci32 (by decide) ((hbm_2E.otherEq ebBid hne_eb).trans heb2) (by omega) (by omega)
          (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (by
            rw [vcExprR_binary_mk]
            refine vcR_var rfl (by decide) Val.noConfusion ?_
            refine vcR_var rfl (by decide) Val.noConfusion ?_
            refine vcBin_i32_arith (a := H hVal) (b := tk.extraBase) (res := (H hVal - tk.extraBase : Nat))
              (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl
              (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
              (by omega) (by omega) (by omega)
              ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
          (by
            have hrd := (readVal_eq_of_blocks_eq prog.tags (hbm_2E.otherEq ebBid hne_eb) _ _).trans
              (heb_rd2 (H hVal - tk.extraBase) (by omega))
            rw [show tk.extraBase + (H hVal - tk.extraBase) = H hVal by omega] at hrd
            simpa [Nat.zero_add] using hrd)
          ⟨rfl, rfl, rfl, vcCast_int_pure rfl
            (bv32_cast_eq (by have := tk.extra_le (i := H hVal) (by omega); omega)
              (by have := tk.extra_le (i := H hVal) (by omega); omega))⟩
      · dsimp only [genBitlenRegs, RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte] at hxb_cont ⊢
        exact hxb_cont ob oret og
    · rw [cmpOrd_ge_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hxz : tk.extraFn (H hVal) = 0 := tk.extra_base_zero (by omega)
      rw [hxz] at hxb_cont
      dsimp only [genBitlenRegs, RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte, Sem.ofIntCast] at hxb_cont ⊢
      exact hxb_cont ob oret og

private theorem genBitlen_loop1_body_vc {prog : Prog} {gEnv : Env} {m0 m2 mC : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env} {s0_1 : SymState}
    {stBid ebBid : BlockId} {sblk2 : Block} {tk : TreeKind}
    {hm J maxCode hVal ovf : Nat} {H freq cl : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n r_bits r_xbits r_f : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hs0_mem : s0_1.mem = m2) (hs0_stk : s0_1.stack = []) (hs0_os : s0_1.os = os)
    (hr0_1 : s0_1.regs = genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat))) .undef .undef (.int .i32 0))
    (hst_ptr_or_null : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hsb2 : m2.blocks stBid = some sblk2) (hsrw2 : sblk2.perm = .rw)
    (hssz2 : 5968 ≤ sblk2.size) (hsba2 : sblk2.baseAddr.toNat % 8 = 0)
    (hst_m2 : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m2.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags m2 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (heb_m2 : ∃ ebblk, m2.blocks ebBid = some ebblk ∧ ebblk.perm = .ro ∧ 4 * (tk.elems - tk.extraBase) ≤ ebblk.size ∧
      ∀ j < tk.elems - tk.extraBase,
        Sem.readVal prog.tags m2 ebBid (Int64.ofNat (4 * j)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int))))
    (hS : PShape H hm J tk.elems maxCode) (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hhm_m2 : Sem.readVal prog.tags m2 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_m2 : Sem.readVal prog.tags m2 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_m2 : Sem.readVal prog.tags m2 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_m2 : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hfreq_m2 : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hh1 : hm + 1 ≤ hVal) (hhlt : hVal < HEAP_SIZE)
    (hovf_eq : ovf = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0) (hVal - (hm + 1)))
    (hbm1 : BlkMut m2 mC stBid (GenBitlenModByte tk maxCode))
    (hcl_rd : ∀ q, hm ≤ q → q < hVal →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (cl (H q)))))
    (hdad_cur : ∀ q, hVal ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_cur : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hdl_cur : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hbl_cur : ∀ b ≤ 15, Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (rs (fun i => if H (hm + 1 + i) ≤ maxCode ∧ cl (H (hm + 1 + i)) = b then 1 else 0) (hVal - (hm + 1))))))
    (hopt_cur : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 + rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (cl (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)))))
    (hstat_cur : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 + if tk.hasStatic then rs64 (fun i =>
        if H (hm + 1 + i) ≤ maxCode then
          BitVec.ofNat 64 (freq (H (hm + 1 + i))) * BitVec.ofNat 64 (tk.staticLenFn (H (hm + 1 + i)) + tk.extraFn (H (hm + 1 + i)))
        else 0#64) (hVal - (hm + 1)) else 0#64))) :
    match annStmtAt (genBitlenStmts prog) 14 with
    | .forLoop _ _ (some step1) body1 inv1 meas1 =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let postStep := fun s2 : SymState =>
        vcExprDiscard prog zlibPointerConfig contracts baseEnv s2 [] [] step1
          fun s3 _ _ => if true then meas1 s3 < HEAP_SIZE - hVal ∧ inv1 s0_1 (meas1 s3) s3 else inv1 s0_1 0 s3
      vcStmtGen true prog zlibPointerConfig contracts baseEnv .void
        { normal := postStep, onBreak := ob, onContinue := postStep,
          onReturn := oret, onGoto := og }
        { regs := genBitlenRegs stBid ebBid tk maxCode stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits hVal)) r_n .undef r_bits r_xbits r_f
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ovf)),
          stack := [], mem := mC, os := os }
        body1
    | _ => True := by
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rcases s0_1 with ⟨r0_s, stk0_s, m0_s, os0_s⟩
  dsimp only at hs0_mem hs0_stk hs0_os hr0_1; subst m0_s; subst stk0_s; subst os0_s; subst r0_s
  obtain ⟨sblkC, hsbC, hmetaC, _⟩ := hbm1.blkRel sblk2 hsb2
  have hsrwC : sblkC.perm = .rw := hmetaC.permEq.symm.trans hsrw2
  have hsszC : 5968 ≤ sblkC.size := by rw [hmetaC.sizeEq]; exact hssz2
  have hsbaC : sblkC.baseAddr.toNat % 8 = 0 := by rw [hmetaC.baseAddrEq]; exact hsba2
  have hH_cur : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags mC stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))) := fun q hq1 hq2 =>
    (hbm1.readVal_nat_unchanged hsb2 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hH_m2 q hq1 hq2)
  have hfreq_cur : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))) := fun i hi =>
    ⟨(hfreq_m2 i hi).1, (hbm1.readVal_nat_unchanged hsb2 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨k, hk, _, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)).trans (hfreq_m2 i hi).2⟩
  have hnode_cur : H hVal < tk.treeCap := hS.lt_treeCap (by omega) hhlt
  have hdad_lt_cap : dadP tk.elems hVal < tk.treeCap := hS.dadP_lt_treeCap hh1 hhlt
  have hidx_i : hVal - (hm + 1) < 2 * J := by have := hS.hm_eq; omega
  have hdad_cl_rd : Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * dadP tk.elems hVal + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (cl (dadP tk.elems hVal)))) := by
    have hdeq := hS.dadP_eq (hVal - (hm + 1)) hidx_i
    rw [show hm + 1 + (hVal - (hm + 1)) = hVal by omega] at hdeq
    obtain ⟨q, hq1, hq2, hqe⟩ := hS.appears ((2 * J - 1 - (hVal - (hm + 1))) / 2) (by omega)
    have hql : q < hVal := by have := hS.hm_eq; omega
    rw [hdeq, ← hqe]; exact hcl_rd q hq1 hql
  have hdad_cl_le : cl (dadP tk.elems hVal) ≤ tk.maxLen := by
    have := hC.dad_le hS (hVal - (hm + 1)) hidx_i
    rwa [show hm + 1 + (hVal - (hm + 1)) = hVal by omega] at this
  have hcl_step : cl (H hVal) = min (cl (dadP tk.elems hVal) + 1) tk.maxLen := by
    have := hC.step (hVal - (hm + 1)) hidx_i
    rwa [show hm + 1 + (hVal - (hm + 1)) = hVal by omega] at this
  have hcl_le_ml : cl (H hVal) ≤ tk.maxLen := by rw [hcl_step]; exact Nat.min_le_right _ _
  have hovf_le : ovf ≤ 573 := by
    have := rs_le (n := hVal - (hm + 1)) (F := fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0)
      (G := fun _ => 1) (fun _ _ => by split <;> omega)
    rw [rs_const] at this; omega
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt]
  intro ob oret og
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (H hVal))) rfl rfl ⟨_, rfl⟩ ?_ ?_
  · refine vcExprR_arr_elem (baseOff := 3008) (idx := hVal) (el := .int .i32) (k := .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsbC (by omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (hH_cur hVal (by omega) hhlt)
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let rawB : Nat := cl (dadP tk.elems hVal) + 1
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits rawB)) rfl rfl ⟨_, rfl⟩ ?_ ?_
  · rw [vcExprR_binary_mk]
    refine TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsbC (by omega) (by omega)
      (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (TreesBuild.vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hsbC (by omega) (by omega)
        (Or.inr ⟨rfl, Or.inr rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (hdad_cur hVal (Nat.le_refl _) hhlt)
        ⟨rfl, rfl, rfl, .u16, _, rfl, u16_idx (by omega)⟩)
      hdad_cl_rd ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_arith (a := cl (dadP tk.elems hVal)) (b := 1) (res := rawB) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
      (u16_valIntNum (by omega)) (by decide) (by omega) (by decide) (by omega)
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩
  dsimp only
  let ovf' : Nat := ovf + (if cl (dadP tk.elems hVal) = tk.maxLen then 1 else 0)
  have hovf'_le : ovf' ≤ 574 := by dsimp only [ovf']; split <;> omega
  have hovf'_eq : ovf' = rs (fun i => if cl (dadP tk.elems (hm + 1 + i)) = tk.maxLen then 1 else 0)
      (hVal + 1 - (hm + 1)) := by
    rw [show hVal + 1 - (hm + 1) = (hVal - (hm + 1)) + 1 by omega, rs_succ,
      show hm + 1 + (hVal - (hm + 1)) = hVal by omega, ← hovf_eq]
  have hafter_clamp := genBitlen_loop1_after_clamp_vc (contracts := contracts) (baseEnv := baseEnv) (os := os)
    (ebBid := ebBid) (r_xbits := r_xbits) (r_f := r_f)
    h hst_ptr_or_null hsb2 hsrw2 hssz2 hsba2 hsbC hsrwC hsszC hsbaC
    hst_m2 heb_m2 hS hC hhm_m2 hopt_m2 hstat_m2 hH_m2 hfreq_m2 hfreq_cur
    hh1 hhlt hnode_cur hcl_le_ml hovf'_le hovf'_eq hbm1
    hcl_rd hdad_cur hzero_cur hdl_cur hbl_cur hopt_cur hstat_cur
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt] at hafter_clamp
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcBin_i32_cmp (a := rawB) (b := tk.maxLen) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega))
    (by omega) (by omega) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hov_now : tk.maxLen < rawB
  · rw [cmpOrd_gt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hdad_eq_ml : cl (dadP tk.elems hVal) = tk.maxLen := by omega
    have hcl_eq_ml : cl (H hVal) = tk.maxLen := by rw [hcl_step]; omega
    have hovf'_eq1 : ovf' = ovf + 1 := by simp [ovf', hdad_eq_ml]
    rw [vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) rfl rfl ⟨_, rfl⟩
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩) ?_
    dsimp only
    refine vcD_var_incDec_i32 (op := .postInc) (a := ovf) (a' := (ovf + 1 : Nat))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only [genBitlenRegs, RegEnv.set, List.length, beq_iff_eq, String.reduceEq, ↓reduceIte] at hafter_clamp ⊢
    rw [hcl_eq_ml, hovf'_eq1] at hafter_clamp
    exact hafter_clamp _ _ _
  · rw [cmpOrd_gt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hdad_ne_ml : cl (dadP tk.elems hVal) ≠ tk.maxLen := by omega
    have hcl_eq_raw : cl (H hVal) = rawB := by rw [hcl_step]; omega
    have hovf'_eq0 : ovf' = ovf := by simp [ovf', hdad_ne_ml]
    dsimp only [genBitlenRegs, RegEnv.set, List.length, beq_iff_eq, String.reduceEq, ↓reduceIte] at hafter_clamp ⊢
    rw [hcl_eq_raw, hovf'_eq0] at hafter_clamp
    exact hafter_clamp _ _ _

/-! ## 3. Loop 0, Root Init, Loop 1, `genBitlen_vcFn`, and `genBitlenSpec` -/

private theorem genBitlen_loops01_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {baseEnv : Env}
    {stBid ebBid : BlockId} {sblk ebblk : Block} {tk : TreeKind}
    {hm J maxCode : Nat} {H freq cl : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (heb_b : m.blocks ebBid = some ebblk) (heb_ro : ebblk.perm = .ro)
    (heb_sz : 4 * (tk.elems - tk.extraBase) ≤ ebblk.size)
    (heb_rd : ∀ j < tk.elems - tk.extraBase,
      Sem.readVal prog.tags m ebBid (Int64.ofNat (4 * j)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt 32 (tk.extraFn (tk.extraBase + j) : Int))))
    (hst_ptr_or_null : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hst_prop : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags m stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (hS : PShape H hm J tk.elems maxCode) (hC : Clamped H hm J tk.elems tk.maxLen cl)
    (hmc_rd : Sem.readVal prog.tags m stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhm_rd : Sem.readVal prog.tags m stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hopt_rd : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_rd : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hH_rd : ∀ q, hm ≤ q → q < HEAP_SIZE →
      Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))))
    (hdad_rd : ∀ q, hm < q → q < HEAP_SIZE →
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * H q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_rd : ∀ i ≤ maxCode, (¬ ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H q = i) →
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq_rd : ∀ i ≤ maxCode, freq i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq i))))
    (hdl_init : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv .void
      { normal := fun s' => GenBitlenPost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => GenBitlenPost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := genBitlenRegs stBid ebBid tk maxCode stVal .undef .undef .undef .undef .undef .undef (.int .i32 0),
        stack := [], mem := m, os := os }
      ((genBitlenStmts prog).drop 12) := by
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hm_eq := hS.hm_eq
  have hJ1 := hS.J1
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_u16 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  have hba2 : sblk.baseAddr.toNat % 2 = 0 := by omega
  have hnode_lt : ∀ q, hm ≤ q → q < HEAP_SIZE → H q < tk.treeCap := fun _ h1 h2 => hS.lt_treeCap h1 h2
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_forLoop_mk]
  dsimp only
  constructor
  · refine vcD_var_assign_eq (cv := .int .i32 0) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl (by decide)⟩) ?_
    exact ⟨stBid, ebBid, sblk, tk, maxCode, 0, stVal, rfl, rfl, rfl, hmc_lt, rfl, rfl,
      by omega, rfl, hsb, hsrw, hssz, hsba,
      (BlkMut.refl m stBid).mono (fun _ hc => False.elim hc), fun _ hb => by omega⟩
  · rintro n0 s1 ⟨stBid', ebBid', sblk', tk', maxCode', bitsVal, stVal', hstk1, _, hos1, hmc_lt', hr0_eq, hr1_eq,
      hbits_le, _, _, _, _, _, hbm0, hbl_zero⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := genBitlenRegs_inj (by omega) (by have := tk'.bounds; omega) hr0_eq
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hstk1 hos1 hr1_eq hbm0 hbl_zero; subst stk1; subst os1; subst r1
    obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm0.blkRel sblk hsb
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := bitsVal) (b := 15) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    dsimp only [vcBranch, vcTruthy]
    by_cases hblt : bitsVal ≤ 15
    · rw [cmpOrd_le_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_expr_mk]
      refine vcExprDiscard_arr_write_int (baseOff := 2976) (idx := bitsVal) (el := .typedef "ush" (.int .u16)) (k := .u16) (elemSz := 2)
        (v := 0#16) rfl rfl hsz_u16 rfl hsb1 (hmeta1.permEq.symm.trans hsrw)
        (by rw [hmeta1.baseAddrEq]; exact hba2) (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
        (by rw [hmeta1.sizeEq]; omega) (by omega)
        (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_count rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
      intro m1' hbm_w hrd_w; dsimp only at *
      refine vcD_var_incDec_i32 (op := .postInc) (a := bitsVal) (a' := (bitsVal + 1 : Nat))
        rfl (by dsimp only; omega) (by omega) (by omega) ?_
      refine ⟨by rw [show (gbLoop0Ann prog).meas _ = 16 - (BitVec.ofInt IntKind.i32.bits ((bitsVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
        stBid, ebBid, sblk, tk, maxCode, bitsVal + 1, stVal, rfl, rfl, rfl, hmc_lt, rfl, rfl,
        by omega, by rw [show (gbLoop0Ann prog).meas _ = 16 - (BitVec.ofInt IntKind.i32.bits ((bitsVal + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)], hsb, hsrw, hssz, hsba,
        (hbm0.trans hbm_w).mono (fun _ hi => by dsimp only [IntKind.bytes, IntKind.bits] at hi; rcases hi with h1 | h2 <;> omega), fun b hb => ?_⟩
      by_cases e : b = bitsVal
      · subst e; exact hrd_w
      · exact (hbm_w.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_zero b (by omega))
    · rw [cmpOrd_le_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hbits16 : bitsVal = 16 := by omega
      subst hbits16
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
      have hhm1 : Sem.readVal prog.tags m1 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) :=
        (hbm0.readVal_nat_unchanged (off := 5304) hsb (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhm_rd
      have hH1 : ∀ q, hm ≤ q → q < HEAP_SIZE →
          Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
            some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H q))) := fun q hq1 hq2 =>
        (hbm0.readVal_nat_unchanged hsb (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hH_rd q hq1 hq2)
      refine vcExprDiscard_ctData_write_eq h.prog_tags_eq rfl hsz_ct hsb1
        (hmeta1.permEq.symm.trans hsrw) (by rw [hmeta1.baseAddrEq]; exact hba2) htk_b.2.2.2.1
        (by rw [hmeta1.sizeEq]; have := hnode_lt hm (Nat.le_refl _) (by omega); omega)
        (by have := hnode_lt hm (Nat.le_refl _) (by omega); omega)
        (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcExprR_arr_elem (baseOff := 3008) (idx := hm) (el := .int .i32) (k := .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsb1
          (by rw [hmeta1.sizeEq]; omega) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (vcExprR_stField_read h.prog_tags_eq rfl hsb1 fd_heap_max (fun _ _ hc => by cases hc) (by decide) hhm1
            ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
          (hH1 hm (Nat.le_refl _) (by omega))
          ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by have := hnode_lt hm (Nat.le_refl _) (by omega); omega)⟩)
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
      intro m2 hbm_root hrd_root
      dsimp only
      have hroot_cap := hnode_lt hm (Nat.le_refl _) (by omega)
      have hbm_02 : BlkMut m m2 stBid (fun off =>
          (2976 ≤ off ∧ off < 3008) ∨ (tk.treeOff + 4 * H hm + 2 ≤ off ∧ off < tk.treeOff + 4 * H hm + 4)) :=
        hbm0.trans hbm_root
      have hbm_m2 : BlkMut m m2 stBid (GenBitlenModByte tk maxCode) :=
        hbm_02.mono (fun _ hi => hi.elim (fun h1 => Or.inr (Or.inl h1))
          (fun h2 => Or.inl ⟨H hm, hroot_cap, Or.inr (by rw [hS.root]; have := hS.J1; omega), h2⟩))
      rw [vcStmtListGen_cons_mk, vcStmtGen_forLoop_mk]
      dsimp only
      constructor
      · obtain ⟨sblk2, hsb2, hmeta2, _⟩ := hbm_m2.blkRel sblk hsb
        have hhm2 : Sem.readVal prog.tags m2 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) :=
          (hbm_02.readVal_nat_unchanged (off := 5304) hsb (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans hhm_rd
        refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (hm + 1 : Nat))) rfl rfl ⟨_, rfl⟩ ?_ ?_
        · rw [vcExprR_binary_mk]
          refine vcExprR_stField_read h.prog_tags_eq rfl hsb2 fd_heap_max (fun _ _ hc => by cases hc) (by decide) hhm2 ?_
          rw [vcExprR_lit_mk]
          refine vcBin_i32_arith (a := hm) (b := 1) (res := (hm + 1 : Nat)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
            (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega)
            ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩
        · have hne_eb : ebBid ≠ stBid := fun heq => by
            subst heq; rw [hsb, Option.some.injEq] at heb_b; subst heb_b; rw [hsrw] at heb_ro; cases heb_ro
          have hst_m2 : match tk.hasStatic with
              | false => stVal = .null
              | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m2.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
                  4 * tk.elems ≤ stBlk.size ∧
                  ∀ i < tk.elems, Sem.readVal prog.tags m2 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
                    some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))) := by
            cases hhs : tk.hasStatic
            · simp only [hhs] at hst_prop; exact hst_prop
            · simp only [hhs] at hst_prop
              rcases hst_prop with ⟨stB, stBlk, rfl, hstb, hst_ro, hst_sz, hst_rd⟩
              have hne_st : stB ≠ stBid := fun heq => by
                subst heq; rw [hsb, Option.some.injEq] at hstb; subst hstb; rw [hsrw] at hst_ro; cases hst_ro
              exact ⟨stB, stBlk, rfl, (hbm_m2.otherEq stB hne_st).trans hstb, hst_ro, hst_sz,
                fun i hi => (readVal_eq_of_blocks_eq prog.tags (hbm_m2.otherEq stB hne_st) _ _).trans (hst_rd i hi)⟩
          have hopt2 : Sem.readVal prog.tags m2 stBid 5912 (.int .u64) = some (.int .u64 optLen0) :=
            (hbm_02.readVal_nat_unchanged (off := 5912) hsb (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans hopt_rd
          have hstat2 : Sem.readVal prog.tags m2 stBid 5920 (.int .u64) = some (.int .u64 staticLen0) :=
            (hbm_02.readVal_nat_unchanged (off := 5920) hsb (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans hstat_rd
          refine ⟨stBid, ebBid, sblk2, tk, hm, J, maxCode, hm + 1, 0, H, freq, cl, optLen0, staticLen0,
            stVal, .undef, .int .i32 (BitVec.ofInt IntKind.i32.bits (16 : Nat)), .undef, .undef,
            rfl, rfl, rfl, hsb2, hmeta2.permEq.symm.trans hsrw, by rw [hmeta2.sizeEq]; exact hssz,
            by rw [hmeta2.baseAddrEq]; exact hsba, hst_m2,
            ⟨ebblk, (hbm_m2.otherEq ebBid hne_eb).trans heb_b, heb_ro, heb_sz,
              fun j hj => (readVal_eq_of_blocks_eq prog.tags (hbm_m2.otherEq ebBid hne_eb) _ _).trans (heb_rd j hj)⟩,
            hS, hC, hhm2, hopt2, hstat2,
            fun q hq1 hq2 => (hbm_02.readVal_nat_unchanged hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans (hH_rd q hq1 hq2),
            fun i hi => ⟨(hfreq_rd i hi).1, (hbm_02.readVal_nat_unchanged hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans (hfreq_rd i hi).2⟩,
            Nat.le_refl _, by omega, by rw [show (gbLoop1Ann prog).meas _ = HEAP_SIZE - (BitVec.ofInt IntKind.i32.bits ((hm + 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
            rfl, rfl, by simp, (BlkMut.refl m2 stBid).mono (fun _ hc => False.elim hc),
            fun q hq1 hq2 => by have hqm : q = hm := (by omega); subst q; rw [hC.root]; exact hrd_root,
            fun q hq1 hq2 => by
              have hq_cap := hnode_lt q (by omega) hq2
              have hne : H q ≠ H hm := fun heq => by have := hS.inj q hm (by omega) hq2 (Nat.le_refl _) (by omega) heq; omega
              exact (hbm_02.readVal_nat_unchanged hsb (by omega)
                (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans (hdad_rd q hq1 hq2),
            fun i hi hnot => by
              have hne : i ≠ H hm := fun heq => by rw [hS.root] at heq; omega
              exact (hbm_02.readVal_nat_unchanged hsb (by omega)
                (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans (hzero_rd i hi hnot),
            fun i hi => by
              by_cases e : i = H hm
              · subst e; exact ⟨0#16, hrd_root⟩
              · obtain ⟨dl, hdl⟩ := hdl_init i hi
                exact ⟨dl, (hbm_02.readVal_nat_unchanged hsb (by omega)
                  (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).trans hdl⟩,
            fun b hb => by
              simp only [Nat.sub_self, rs_zero]
              exact (hbm_root.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_zero b (by omega)),
            by simp only [Nat.sub_self, rs64_zero, BitVec.add_zero]; exact hopt2,
            by simp only [Nat.sub_self, rs64_zero, ite_self, BitVec.add_zero]; exact hstat2⟩
      · rintro n1 s1 ⟨stBid', ebBid', sblk2', tk', hm', J', maxCode', hVal, ovf, H', freq', cl', optLen0', staticLen0',
          stVal', r_n, r_bits, r_xbits, r_f, hstk1, _, hos1, hsb2', hsrw2', hssz2', hsba2', hst_m2', heb_m2', hS', hC',
          hhm_m2', hopt_m2', hstat_m2', hH_m2', hfreq_m2',
          hh1, hh2, hn1, hr0_eq, hr1_eq, hovf_eq, hbm1, hcl_rd, hdad_cur, hzero_cur, hdl_cur, hbl_cur, hopt_cur, hstat_cur⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := genBitlenRegs_inj (by omega) (by have := tk'.bounds; have := hS'.maxc_lt; omega) hr0_eq
        rcases s1 with ⟨r1, stk1, mC, os1⟩
        dsimp only at hstk1 hos1 hr1_eq hbm1 hcl_rd hdad_cur hzero_cur hdl_cur hbl_cur hopt_cur hstat_cur
        subst stk1; subst os1; subst r1; subst n1
        rw [vcExprR_binary_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        refine vcExprR_heapSize ?_
        refine vcBin_i32_cmp (a := hVal) (b := HEAP_SIZE) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
          (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
        by_cases hhlt : hVal < HEAP_SIZE
        · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          have hbody := genBitlen_loop1_body_vc (contracts := contracts) (baseEnv := baseEnv) (os := os)
            (ebBid := ebBid) (r_n := r_n) (r_bits := r_bits) (r_xbits := r_xbits) (r_f := r_f)
            h rfl rfl rfl rfl hst_ptr_or_null
            hsb2' hsrw2' hssz2' hsba2' hst_m2' heb_m2' hS' hC'
            hhm_m2' hopt_m2' hstat_m2' hH_m2' hfreq_m2' hh1 hhlt hovf_eq hbm1
            hcl_rd hdad_cur hzero_cur hdl_cur hbl_cur hopt_cur hstat_cur
          dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
            annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, annStmtAt] at hbody
          exact hbody _ _ _
        · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          have hh_eq : hVal = HEAP_SIZE := by omega
          subst hh_eq
          have hhm'_eq := hS'.hm_eq
          have hhm_m : Sem.readVal prog.tags m stBid 5304 (.int .i32) =
              some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm')) :=
            (hbm_02.readVal_nat_unchanged (off := 5304) hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).symm.trans hhm_m2'
          have hopt_m : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0') :=
            (hbm_02.readVal_nat_unchanged (off := 5912) hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).symm.trans hopt_m2'
          have hstat_m : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0') :=
            (hbm_02.readVal_nat_unchanged (off := 5920) hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).symm.trans hstat_m2'
          have hH_m : ∀ q, hm' ≤ q → q < HEAP_SIZE →
              Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
                some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H' q))) := fun q hq1 hq2 =>
            (hbm_02.readVal_nat_unchanged hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).symm.trans (hH_m2' q hq1 hq2)
          have hfreq_m : ∀ i ≤ maxCode, freq' i < 65536 ∧
              Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
                some (.int .u16 (BitVec.ofNat 16 (freq' i))) := fun i hi =>
            ⟨(hfreq_m2' i hi).1, (hbm_02.readVal_nat_unchanged hsb (by omega)
              (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with h1 | h2 <;> omega)).symm.trans (hfreq_m2' i hi).2⟩
          have hafter1 := genBitlen_after_loop1_vc (contracts := contracts) (baseEnv := baseEnv) (os := os) (r0Len := r0Len)
            (ebBid := ebBid) (stVal := stVal) (r_n := r_n) (r_bits := r_bits) (r_xb := r_xbits) (r_f := r_f)
            h hsb2' hsrw2' hssz2' hsba2' hbm_m2 hbm1
            hmc_rd hhm_m hopt_m hstat_m hH_m hfreq_m
            hS' hC' hhm_m2' hH_m2' hfreq_m2' hovf_eq hcl_rd hzero_cur hdl_cur hbl_cur hopt_cur hstat_cur
          dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
            annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add, List.drop] at hafter1
          exact hafter1

theorem genBitlen_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_gen_bitlen (genBitlenAnn prog) (GenBitlenPre prog) (GenBitlenPost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, sblk, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
    rfl, hsb, hsrw, hssz, hsba, htd_mem, hS, hmc_rd, hhm_rd, hopt_rd, hstat_rd,
    hH_rd, hdad_rd, hzero_rd, hfreq_rd, hdl_init⟩
  have htk_b := tk.bounds
  have hmc_lt := hS.maxc_lt
  rcases htd_mem with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, htd_dyn, htd_sd,
    hsd_b, hsd_ro, hsd_sz, heb_b, heb_ro, heb_sz, hsd_eb, hsd_base, hsd_elems, hsd_ml, heb_rd, hst_spec⟩
  obtain ⟨stVal, hsd_st, hst_ptr_or_null, hst_prop⟩ : ∃ stVal : Val,
      Sem.readVal prog.tags m sdBid 0 (.ptr ctDataConstTy) = some stVal ∧
      (stVal = .null ∨ ∃ b off, stVal = .ptr b off) ∧
      (match tk.hasStatic with
       | false => stVal = .null
       | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
           4 * tk.elems ≤ stBlk.size ∧
           ∀ i < tk.elems, Sem.readVal prog.tags m stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
             some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i)))) := by
    cases hhs : tk.hasStatic <;> cases stOpt
    · simp only [hhs] at hst_spec ⊢; exact ⟨.null, hst_spec, Or.inl rfl, rfl⟩
    · simp only [hhs] at hst_spec
    · simp only [hhs] at hst_spec
    · rename_i p
      simp only [hhs] at hst_spec ⊢; rcases p with ⟨stB, stBlk⟩; rcases hst_spec with ⟨h0, h1, h2, h3, h4⟩
      exact ⟨.ptr stB 0, h0, Or.inr ⟨stB, 0, rfl⟩, ⟨stB, stBlk, rfl, h1, h2, h3, h4⟩⟩
  let cl : Nat → Nat := mkClamped H hm J tk.elems tk.maxLen
  have hC : Clamped H hm J tk.elems tk.maxLen cl := mkClamped_spec hS
  dsimp only [genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    HAdd.hAdd, Add.add, Nat.add, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map,
    List.any, List.contains, List.elem, Bool.or]
  simp only [Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
    (show treeDescSchema.field? "dyn_tree" = some ⟨"dyn_tree", 0, .ptr ctDataCTy, 8, 8⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide) htd_dyn ?_
  dsimp only [vcCast, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, CTy.stripConst]
  refine ⟨by rw [sizeofTy_ptr]; decide, by rw [alignofTy_ptr]; decide, rfl, Or.inr ⟨_, _, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
    (show treeDescSchema.field? "max_code" = some ⟨"max_code", 8, .int .i32, 4, 4⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide) hmc_rd ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [bv32_cast_bv (by omega) (by omega)]
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  change Sem.readVal prog.tags m sdBid 16 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.extraBase)) at hsd_base
  change Sem.readVal prog.tags m sdBid 24 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) at hsd_ml
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "static_tree" = some ⟨"static_tree", 0, .ptr ctDataConstTy, 8, 8⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_st ?_
  refine vcCast_mono_k (fun _ _ ⟨ht, hb⟩ => ⟨by rw [sizeofTy_ptr]; decide, by rw [alignofTy_ptr]; decide, rfl, ht, hb⟩)
    (vcCast_ptr_bind hst_ptr_or_null ?_)
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  change Sem.readVal prog.tags m sdBid 16 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.extraBase)) at hsd_base
  change Sem.readVal prog.tags m sdBid 24 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) at hsd_ml
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "extra_bits" = some ⟨"extra_bits", 8, .ptr (.const_ (.typedef "intf" (.int .i32))), 8, 8⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_eb ?_
  dsimp only [vcCast, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, CTy.stripConst]
  refine ⟨by rw [sizeofTy_ptr]; decide, by rw [alignofTy_ptr]; decide, rfl, Or.inr ⟨_, _, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  change Sem.readVal prog.tags m sdBid 16 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.extraBase)) at hsd_base
  change Sem.readVal prog.tags m sdBid 24 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) at hsd_ml
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "extra_base" = some ⟨"extra_base", 16, .int .i32, 4, 4⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_base ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [bv32_cast_bv (by omega) (by omega)]
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  change Sem.readVal prog.tags m sdBid 16 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.extraBase)) at hsd_base
  change Sem.readVal prog.tags m sdBid 24 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.maxLen)) at hsd_ml
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "max_length" = some ⟨"max_length", 24, .int .i32, 4, 4⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_ml ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [bv32_cast_bv (by omega) (by omega)]
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]; dsimp only [List.map]; rw [vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [← sizeofTy_unqual, show (CTy.typedef "ush" (.int .u16)).unqual = .int .u16 from rfl, sizeofTy_int]; decide,
          by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [show BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)) = (0 : BitVec IntKind.i32.bits) from rfl]
  rw [vcDeclList_nil_mk]; dsimp only [List.length]
  have h01 := genBitlen_loops01_vc (contracts := (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts)
    (baseEnv := gEnv) (os := os) (r0Len := 2) (stVal := stVal)
    h hsb hsrw hssz hsba heb_b heb_ro heb_sz heb_rd
    hst_ptr_or_null hst_prop hS hC hmc_rd hhm_rd hopt_rd hstat_rd hH_rd hdad_rd hzero_rd hfreq_rd hdl_init
  dsimp only [genBitlenStmts, genBitlenAnn, loopAt6, treesTU_fn_gen_bitlen, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop] at h01
  exact h01

noncomputable def genBitlenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_gen_bitlen (GenBitlenPre prog) (GenBitlenPost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_gen_bitlen (genBitlenAnn prog) (GenBitlenPre prog) (GenBitlenPost prog)
    h.prog_fns_gen_bitlen (genBitlenAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_gen_bitlen] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (genBitlen_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, sblk, tk, _, _, _, _, _, _, _, rfl, hsb, _⟩
      ⟨_, rfl, stBid', _, _, _, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with hsb_eq _; subst hsb_eq
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect ((hslot.agree stBid hnot).trans hsb),
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨rfl, rfl, stBid, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
       cl, blFinal, lenFinal, harg, hmc, hhm, hopt0, hstat0, hH0, hfr0,
       hS, hC, hbl_eq, hbm, hbl0, hbl_hi, hkcL, hkc15, hbl_rd, hlen_rd, hlen_iff, hdl_rd,
       hcnt, hov0, hov_pos, hopt1, hstat1⟩
    have hag : m2.blocks stBid = m1.blocks stBid := hblks stBid
    exact ⟨rfl, rfl, stBid, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
      cl, blFinal, lenFinal, harg, hmc, hhm, hopt0, hstat0, hH0, hfr0,
      hS, hC, hbl_eq,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      hbl0, hbl_hi, hkcL, hkc15,
      fun b hb => ⟨(hbl_rd b hb).1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hbl_rd b hb).2⟩,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hlen_rd i hi).2⟩,
      hlen_iff,
      fun i hi => let ⟨dl, hdl⟩ := hdl_rd i hi; ⟨dl, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hdl⟩,
      hcnt, hov0, hov_pos,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hopt1,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hstat1⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, sblk, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
       rfl, hsb, hsrw, hssz, hsba, htd, hS, hmc, hhm, hopt0, hstat0, hH0, hdad, hzero, hfr, hdl⟩
    have hs_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    rcases htd with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, r0, r16, hsd_b, hsd_ro, hsd_sz,
      heb_b, heb_ro, heb_sz, r_eb, r_base, r_el, r_ml, heb_rd, hst_sp⟩
    have hsd_eq := hslot.agree sdBid (hslot.not_mem_of_some hsd_b)
    have heb_eq := hslot.agree ebBid (hslot.not_mem_of_some heb_b)
    refine ⟨stBid, sblk, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
      rfl, hs_eq.trans hsb, hsrw, hssz, hsba,
      ⟨sdBid, ebBid, sdblk, ebblk, stOpt,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r0,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r16,
        hsd_eq.trans hsd_b, hsd_ro, hsd_sz, heb_eq.trans heb_b, heb_ro, heb_sz,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_eb,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_base,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_el,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_ml,
        fun j hj => (readVal_eq_of_blocks_eq prog.tags heb_eq _ _).trans (heb_rd j hj), ?_⟩,
      hS,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hmc,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hhm,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hstat0,
      fun q a b => (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hH0 q a b),
      fun q a b => (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hdad q a b),
      fun i a b => (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hzero i a b),
      fun i a => ⟨(hfr i a).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hfr i a).2⟩,
      fun i a => let ⟨dl, hd⟩ := hdl i a; ⟨dl, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hd⟩⟩
    cases hhs : tk.hasStatic <;> cases stOpt
    · simp only [hhs] at hst_sp ⊢; exact (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans hst_sp
    · simp only [hhs] at hst_sp
    · simp only [hhs] at hst_sp
    · rename_i p
      simp only [hhs] at hst_sp ⊢; rcases p with ⟨stB, stBlk⟩
      rcases hst_sp with ⟨h0, h1, h2, h3, h4⟩
      have hst_eq := hslot.agree stB (hslot.not_mem_of_some h1)
      exact ⟨(readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h0, hst_eq.trans h1, h2, h3,
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (h4 i hi)⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, sblk, _, _, _, _, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, rfl, stBid', tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
       cl, blFinal, lenFinal, harg, hmc, hhm, hopt0, hstat0, hH0, hfr0,
       hS, hC, hbl_eq, hbm, hbl0, hbl_hi, hkcL, hkc15, hbl_rd, hlen_rd, hlen_iff, hdl_rd,
       hcnt, hov0, hov_pos, hopt1, hstat1⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hsb_eq _; subst hsb_eq
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hs_in := hslot.agree stBid hnot
    have hs_drop : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
      dropBlks_blocks_not_mem _ _ hnot
    exact ⟨rfl, rfl, stBid, tk, hm, J, maxCode, H, freq, optLen0, staticLen0,
      cl, blFinal, lenFinal, harg,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hmc,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hhm,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hstat0,
      fun q a b => (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hH0 q a b),
      fun i a => ⟨(hfr0 i a).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hfr0 i a).2⟩,
      hS, hC, hbl_eq, hbm.dropBlks_step hslot hnot, hbl0, hbl_hi, hkcL, hkc15,
      fun b hb => ⟨(hbl_rd b hb).1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hbl_rd b hb).2⟩,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hlen_rd i hi).2⟩,
      hlen_iff,
      fun i hi => let ⟨dl, hdl⟩ := hdl_rd i hi; ⟨dl, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hdl⟩,
      hcnt, hov0, hov_pos,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hopt1,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hstat1⟩

end Zlib.Proof.TreesBitlen
