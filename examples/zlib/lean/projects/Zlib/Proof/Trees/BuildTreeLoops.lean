import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.BuildTreeSetup

/-!
# `build_tree` Heap-Build, Huffman-Merge, & Tail VC Proofs (`Zlib.Proof.TreesBuildTreeLoops`)

Proves Loops 2 and 3 of `build_tree` (`Zlib/Code/trees.c.lean:270–295`) plus the post-merge calls to
`gen_bitlen` and `gen_codes`. Every theorem is `≤ 250` LOC.
-/

namespace Zlib.Proof.TreesBuildTreeLoops

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.HuffmanOpt2 Zlib.Proof.Math.HuffmanOpt3

set_option maxRecDepth 4096

/-! ## 1. Post-Loop-3 Tail (`s->heap[--s->heap_max] = s->heap[1]; gen_bitlen; gen_codes;`) -/

private theorem buildTree_tail_genCodes_vc {prog : Prog} {gEnv : Env} {m0 m mL3 mB mC : Mem}
    {os0 os : OSState} {contracts : ContractEnv} {stBid : BlockId} {sblkL3 sblkB sblkC : Block}
    {tk : TreeKind} {K maxCode hm : Nat}
    {freq0 freq1 freq' Hfinal H' cl blFinal lenFinal0 fw Hcur Hhi : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n r_m : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fgc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog))
    (hctr_gc : contracts "gen_codes" = some fgc.spec.toCallContract)
    (hsbL3 : mL3.blocks stBid = some sblkL3) (hsbB : mB.blocks stBid = some sblkB)
    (hsbC : mC.blocks stBid = some sblkC) (hsrwC : sblkC.perm = .rw)
    (hsszC : 5968 ≤ sblkC.size) (hsbaC : sblkC.baseAddr.toNat % 8 = 0)
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hK2 : 2 ≤ K) (hKle : K ≤ tk.elems) (hmc1 : 1 ≤ maxCode) (hmc_lt : maxCode < tk.elems) (hhm_def : hm = 573 - 2 * (K - 1) - 1)
    (hleaf_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ Hfinal q = i) ↔ freq1 i ≠ 0)
    (hS' : PShape H' hm (K - 1) tk.elems maxCode) (hC' : Clamped H' hm (K - 1) tk.elems tk.maxLen cl)
    (hfreq1_def : ∀ i < tk.elems, freq1 i = if D i then 1 else freq0 i)
    (hD_prop : ∀ i < tk.elems, D i = true → i ≤ maxCode ∧ i < 3 ∧ freq0 i = 0)
    (hhi_zero : ∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ D i = false)
    (hdummy_K2 : (∃ i < tk.elems, D i = true) → K = 2)
    (hbm0_B : BlkMut m mB stBid (BuildTreeModByte tk))
    (hbm_L3_B : BlkMut mL3 mB stBid (fun off => (3008 + 4 * hm ≤ off ∧ off < 3008 + 4 * hm + 4) ∨ (5304 ≤ off ∧ off < 5308)))
    (hbm_BC : BlkMut mB mC stBid (GenBitlenModByte tk maxCode))
    (hmc_B : Sem.readVal prog.tags mB stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhl_rd : Sem.readVal prog.tags mL3 stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)))
    (hhm_mB : Sem.readVal prog.tags mB stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)))
    (hzero_el : ∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfcdl_L3 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_L3 : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags mL3 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hH_eq : ∀ q, hm ≤ q → q < HEAP_SIZE → H' q = Hfinal q) (hfr_eq : ∀ i ≤ maxCode, freq' i = freq1 i)
    (hbl0 : blFinal 0 = 0) (hkc15 : kc blFinal 15 = 2 ^ 15)
    (hbl_rd : ∀ b ≤ 15, blFinal b ≤ maxCode + 1 ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (2976 + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFinal b))))
    (hlen_rd : ∀ i ≤ maxCode, lenFinal0 i ≤ tk.maxLen ∧
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFinal0 i))))
    (hlen_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) ↔ 1 ≤ lenFinal0 i)
    (hdl_C : ∀ i < tk.treeCap, ∃ dl : BitVec 16,
      Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hcnt_eq : ∀ b, 1 ≤ b → b ≤ 15 → countBefore lenFinal0 b (maxCode + 1) = blFinal b)
    (hov0 : ovfC H' hm (K - 1) tk.elems tk.maxLen cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) → lenFinal0 i = cl i)
    (hopt_C : Sem.readVal prog.tags mC stBid 5912 (.int .u64) =
      some (.int .u64 ((optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems) +
        rs64 (fun i => if 1 ≤ lenFinal0 i then
          BitVec.ofNat 64 (freq' i) * BitVec.ofNat 64 (lenFinal0 i + tk.extraFn i) else 0#64) (maxCode + 1))))
    (hstat_C : Sem.readVal prog.tags mC stBid 5920 (.int .u64) =
      some (.int .u64 ((staticLen0 - if tk.hasStatic then
          rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) +
        if tk.hasStatic then rs64 (fun i => if 1 ≤ lenFinal0 i then
          BitVec.ofNat 64 (freq' i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) else 0#64)))
    (hhist : MergeHist tk.elems maxCode K (K - 1) fw Hcur Hhi)
    (hHf : ∀ q, Hfinal q = if q = hm then Hcur 1 else Hhi q)
    (hfw : ∀ u < tk.elems, fw u = freq1 u)
    (hblF : blFinal = repairIter tk.maxLen (ovfC H' hm (K - 1) tk.elems tk.maxLen cl / 2) (blC H' hm (K - 1) maxCode cl))
    (hmonoL : 0 < ovfC H' hm (K - 1) tk.elems tk.maxLen cl →
      ∀ q1 q2, hm < q1 → q1 < q2 → q2 < HEAP_SIZE → H' q1 ≤ maxCode → H' q2 ≤ maxCode →
        lenFinal0 (H' q1) ≤ lenFinal0 (H' q2)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
      { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := buildTreeRegs stBid tk stVal r_n r_m
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (K - 1)))),
        stack := [], mem := mC, os := os }
      ((buildTreeStmts prog).drop 15) := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hMB : MAX_BITS = 15 := rfl
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gen_codes ?_
  dsimp only [CTy.unqual]; rw [hctr_gc]; dsimp only [CallSpec.toCallContract]
  refine ⟨fgc.sym_eq, fgc.retTy_eq.symm, by rw [fgc.paramTys_eq], fgc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  unfold vcCast vcPureCast?
  simp only [show ∀ t : CTy, t.ptr.unqual.isVoid = false from fun _ => rfl, Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.unqual, CTy.intKind?]
  rw [vcCallArgs_cons_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_array h.prog_tags_eq rfl hsbC fd_bl_count rfl (by decide) ?_
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco_gc : Sem.coerceCallArgs mC fgc.spec.paramTys fgc.spec.variadic
      [(.ptr stBid (Int64.ofNat tk.treeOff), .ptr (.typedef "ct_data" (.structTy "ct_data_s"))),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
       (.ptr stBid (Int64.ofNat 2976), .ptr (.typedef "ush" (.int .u16)))] =
      some [.ptr stBid (Int64.ofNat tk.treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode),
            .ptr stBid (Int64.ofNat 2976)] := by
    unfold Sem.coerceCallArgs
    rw [fgc.paramTys_eq, fgc.variadic_eq]
    dsimp only [treesTU_fn_gen_codes, List.map, List.length, guard,
      List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux,
      Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast,
      bind, Option.bind, pure, Pure.pure]
    simp only [beq_self_eq_true, ↓reduceIte, show IntKind.i32.signed = true from rfl,
      Bool.false_eq_true, BitVec.ofInt_toInt]
  rw [hco_gc]; dsimp only; rw [fgc.pre_eq]
  refine ⟨⟨stBid, stBid, tk.treeOff, 2976, maxCode, sblkC, sblkC, blFinal, lenFinal0,
    rfl, by omega, hsbC, hsrwC, by omega, htk_b.2.2.2.1, by omega, by omega,
    hsbC, by omega, by decide, by omega, by decide, Or.inr (Or.inl (by omega)),
    fun b hb => ⟨by have := (hbl_rd b (by omega)).1; omega, (hbl_rd b (by omega)).2⟩,
    hbl0, by rw [hMB]; exact Nat.le_of_eq hkc15,
    fun i hi => ⟨by have := (hlen_rd i hi).1; omega, (hlen_rd i hi).2⟩,
    fun b hb1 hb15 => by rw [hMB] at hb15; exact Nat.le_of_eq (hcnt_eq b hb1 hb15)⟩, ?_⟩
  intro rv_gc mD osD hpost_gc
  rw [fgc.post_eq] at hpost_gc
  rcases hpost_gc with ⟨rfl, rfl, tBid', blBid', tOff', blOff', maxCode'', lenFn'',
    harg_gc, hmc_gc, htoff_gc, hlen_gc, hbm_CD, hcode_D⟩
  injection harg_gc with h1 t1; injection t1 with h2 _
  injection h1 with htb_eq hoff_eq; subst tBid'
  have htOff_eq : tOff' = tk.treeOff := by
    have hti := congrArg Int64.toInt hoff_eq
    rw [TreesBuild.int64_ofNat_toInt tOff' htoff_gc, TreesBuild.int64_ofNat_toInt tk.treeOff (by omega)] at hti; omega
  subst tOff'
  injection h2 with _ hmc_bv
  have hmc_eq2 : maxCode'' = maxCode := by
    have hti := congrArg BitVec.toInt hmc_bv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst maxCode''
  have hlenFn_eq : ∀ i ≤ maxCode, lenFn'' i = lenFinal0 i := by
    intro i hi
    have := (hlen_gc i hi).1; have := (hlen_rd i hi).1
    have heq := (hlen_gc i hi).2.symm.trans (hlen_rd i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; exact htn
  have hbm_BCD := hbm_BC.trans hbm_CD
  have hbm_all : BlkMut m mD stBid (BuildTreeModByte tk) :=
    (hbm0_B.trans hbm_BCD).mono (fun _ hi => by
      rcases hi with h0 | ((⟨i, hi, _, _, _⟩ | h2 | h3 | h4) | ⟨i, hi, _, _, _⟩)
      · exact h0
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩)
  let lenFinal : Nat → Nat := fun i => if i ≤ maxCode then lenFinal0 i else 0
  have hlen_iff_f1 : ∀ i ≤ maxCode, freq1 i ≠ 0 ↔ 1 ≤ lenFinal i := by
    intro i hi
    simp only [lenFinal, hi, ↓reduceIte]
    rw [← hleaf_iff i hi, ← hlen_iff i hi]
    constructor <;> (rintro ⟨q, hq1, hq2, hq_eq⟩; refine ⟨q, hq1, hq2, ?_⟩)
    · exact (hH_eq q (by omega) hq2).trans hq_eq
    · exact (hH_eq q (by omega) hq2).symm.trans hq_eq
  have hdummy_len1 : (∃ i < tk.elems, D i = true) → ∀ i ≤ maxCode, 1 ≤ lenFinal i → lenFinal i = 1 := by
    intro hD i hi hpos
    have hK_eq2 : K = 2 := hdummy_K2 hD
    have hJ1 : K - 1 = 1 := by omega
    simp only [lenFinal, hi, ↓reduceIte] at hpos ⊢
    exact lenFinal_eq_one_of_J1 (hJ1 ▸ hS') (hJ1 ▸ hC') (hJ1 ▸ hov0) (hJ1 ▸ hlen_iff) i hi hpos
  have ⟨hopt_cancel, hstat_cancel⟩ :=
    dummy_cancel_opt_static (optLen0 := optLen0) (staticLen0 := staticLen0)
      hmc_lt hfreq1_def hD_prop hhi_zero hlen_iff_f1 hdummy_len1
  dsimp only [SymState.exitBlock, SymState.exitFn, List.take_zero, List.map_nil, freeStack_nil]
  refine ⟨rfl, rfl, stBid, tk, maxCode, hm, freq0, lenFinal, optLen0, staticLen0,
    rfl, hopt0, hstat0, hfreq0, hbm_all, hmc1, hmc_lt, by omega, by omega,
    (hbm_BCD.readVal_nat_unchanged hsbB (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
      rintro j hj ((⟨k, hk, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, _, _, _⟩) <;> omega)).trans hmc_B,
    ((hbm_L3_B.trans hbm_BCD).readVal_nat_unchanged (off := 5300) hsbL3 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
      rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ((⟨k, hk, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, _, _, _⟩)) <;> omega)).trans hhl_rd,
    (hbm_BCD.readVal_nat_unchanged (off := 5304) hsbB (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
      rintro j hj ((⟨k, hk, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, _, _, _⟩) <;> omega)).trans hhm_mB,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi_el
    by_cases hi : i ≤ maxCode
    · simp only [lenFinal, hi, ↓reduceIte]
      exact ⟨(hlen_rd i hi).1, (hbm_CD.readVal_nat_unchanged hsbC (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
        rintro j hj ⟨k, _, _, _, _⟩; omega)).trans (hlen_rd i hi).2⟩
    · simp only [lenFinal, hi, ↓reduceIte]
      have ⟨hf0z, hDz⟩ := hhi_zero i (by omega) hi_el
      have hf1z : freq1 i = 0 := by rw [hfreq1_def i hi_el, hDz]; simp [hf0z]
      refine ⟨by omega, ((hbm_L3_B.trans hbm_BCD).readVal_nat_unchanged hsbL3 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
        rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ((⟨k, hk, hkor, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, _, _, _⟩))
        · omega
        · omega
        · rcases hkor with hkl | hkr <;> omega
        all_goals omega)).trans (hzero_el i hi_el hf1z)⟩
  · intro i hgt hlt
    exact ⟨(hhi_zero i hgt hlt).1, by simp [lenFinal, show ¬ i ≤ maxCode by omega]⟩
  · intro i hi_el hnz
    by_cases hi : i ≤ maxCode
    · refine (hlen_iff_f1 i hi).mp ?_; rw [hfreq1_def i hi_el]; cases D i <;> simp [hnz]
    · exact absurd (hhi_zero i (by omega) hi_el).1 hnz
  · intro i hi hnz
    simp only [lenFinal, hi, ↓reduceIte] at hnz ⊢; rw [← hlenFn_eq i hi] at hnz ⊢
    exact hcode_D i hi hnz
  · intro i hi_cap
    obtain ⟨dl, hdl⟩ := hdl_C i hi_cap
    have hdl_D : Sem.readVal prog.tags mD stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) :=
      (hbm_CD.readVal_nat_unchanged hsbC (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, _, _, _, _⟩; omega)).trans hdl
    by_cases hcd : i ≤ maxCode ∧ lenFn'' i ≠ 0
    · obtain ⟨c, _, hc_rd⟩ := hcode_D i hcd.1 hcd.2; exact ⟨BitVec.ofNat 16 c, dl, hc_rd, hdl_D⟩
    · obtain ⟨fc, _, hfc, _⟩ := hfcdl_L3 i hi_cap
      refine ⟨fc, dl, ((hbm_L3_B.trans hbm_BCD).readVal_nat_unchanged hsbL3 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
        rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ((⟨k, hk, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, hknz, h1, h2⟩))
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have hne_ik : i ≠ k := fun heq => hcd (heq ▸ ⟨hk, hknz⟩); omega)).trans hfc, hdl_D⟩
  · intro b hb
    exact ⟨BitVec.ofNat 16 (blFinal b), (hbm_CD.readVal_nat_unchanged hsbC (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, hk, _, _, _⟩; omega)).trans (hbl_rd b (by omega)).2⟩
  · intro i hi573
    obtain ⟨dv, hdv⟩ := hdep_L3 i hi573
    exact ⟨dv, ((hbm_L3_B.trans hbm_BCD).readVal_nat_unchanged hsbL3 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
      rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ((⟨k, hk, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨k, hk, _, _, _⟩)) <;> omega)).trans hdv⟩
  · have hopt_D : Sem.readVal prog.tags mD stBid 5912 (.int .u64) = _ :=
      (hbm_CD.readVal_nat_unchanged (off := 5912) hsbC (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, hk, _, _, _⟩; omega)).trans hopt_C
    have heq_opt : rs64 (fun i => if 1 ≤ lenFinal0 i then
          BitVec.ofNat 64 (freq' i) * BitVec.ofNat 64 (lenFinal0 i + tk.extraFn i) else 0#64) (maxCode + 1) =
        rs64 (fun i => if 1 ≤ lenFinal i then
          BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (lenFinal i + tk.extraFn i) else 0#64) (maxCode + 1) := by
      apply rs64_congr; intro i hi
      simp only [lenFinal, show i ≤ maxCode by omega, ↓reduceIte, hfr_eq i (by omega)]
    rw [heq_opt, hopt_cancel] at hopt_D; exact hopt_D
  · have hstat_D : Sem.readVal prog.tags mD stBid 5920 (.int .u64) = _ :=
      (hbm_CD.readVal_nat_unchanged (off := 5920) hsbC (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, hk, _, _, _⟩; omega)).trans hstat_C
    have heq_st : (if tk.hasStatic then rs64 (fun i => if 1 ≤ lenFinal0 i then
          BitVec.ofNat 64 (freq' i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) else 0#64) =
        (if tk.hasStatic then rs64 (fun i => if 1 ≤ lenFinal i then
          BitVec.ofNat 64 (freq1 i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i) else 0#64) (maxCode + 1) else 0#64) := by
      cases tk.hasStatic
      · rfl
      · simp only [↓reduceIte]; apply rs64_congr; intro i hi
        simp only [lenFinal, show i ≤ maxCode by omega, ↓reduceIte, hfr_eq i (by omega)]
    rw [heq_st, hstat_cancel] at hstat_D; exact hstat_D
  · intro hml15 hW alt halt hk
    have hHS : HEAP_SIZE = 573 := rfl
    by_cases hK2eq : K = 2
    · have hJ1 : K - 1 = 1 := by omega
      have hle1 := Zlib.Proof.Math.HuffmanOpt.nearOpt_of_len_le_one (N := tk.elems) (f := freq0) (len := lenFinal)
        (fun i hi hnz => by
          have hi' : i ≤ maxCode := by
            apply Classical.byContradiction; intro hc; exact hnz (hhi_zero i (by omega) hi).1
          have hpos : 1 ≤ lenFinal i := (hlen_iff_f1 i hi').mp (by rw [hfreq1_def i hi]; cases D i <;> simp [hnz])
          have hpos0 : 1 ≤ lenFinal0 i := by simpa [lenFinal, hi'] using hpos
          have := lenFinal_eq_one_of_J1 (hJ1 ▸ hS') (hJ1 ▸ hC') (hJ1 ▸ hov0) (hJ1 ▸ hlen_iff) i hi' hpos0
          simp only [lenFinal, hi', ↓reduceIte]; omega) alt halt hk
      omega
    · have hnoD : ∀ i < tk.elems, D i = false := fun i hi => by
        cases hD : D i
        · rfl
        · exact absurd (hdummy_K2 ⟨i, hi, hD⟩) hK2eq
      have hf01 : ∀ i < tk.elems, freq1 i = freq0 i := fun i hi => by rw [hfreq1_def i hi, hnoD i hi]; rfl
      rw [hml15] at hC' hov0
      exact nearOpt_of_mergeHist hhist hK2 hmc_lt hhm_def hS' hC'
        (fun q hq1 hq2 => by rw [hH_eq q (by omega) (by omega), hHf, ite_eq_right (by omega)])
        (by rw [hH_eq hm (Nat.le_refl _) (by omega), hHf, ite_eq_left rfl])
        (fun u hu hnz => by
          obtain ⟨q, hq1, hq2, hq⟩ := (hleaf_iff u hu).mpr (by rw [← hfw u (by omega)]; exact hnz)
          exact ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).trans hq⟩)
        (fun hz i hi hq => by simp only [lenFinal, hi, ↓reduceIte]; exact hov0 hz i hi hq)
        (fun u hu => by rw [hfw u (by omega), hf01 u (by omega)])
        (fun u hu1 hu2 => (hhi_zero u hu1 hu2).1) hW alt halt hk
  · intro hml15 hW alt halt hk
    have hHS : HEAP_SIZE = 573 := rfl
    by_cases hK2eq : K = 2
    · have hJ1 : K - 1 = 1 := by omega
      have hle1 := Zlib.Proof.Math.HuffmanOpt.nearOpt_of_len_le_one (N := tk.elems) (f := freq0) (len := lenFinal)
        (fun i hi hnz => by
          have hi' : i ≤ maxCode := by
            apply Classical.byContradiction; intro hc; exact hnz (hhi_zero i (by omega) hi).1
          have hpos : 1 ≤ lenFinal i := (hlen_iff_f1 i hi').mp (by rw [hfreq1_def i hi]; cases D i <;> simp [hnz])
          have hpos0 : 1 ≤ lenFinal0 i := by simpa [lenFinal, hi'] using hpos
          have := lenFinal_eq_one_of_J1 (hJ1 ▸ hS') (hJ1 ▸ hC') (hJ1 ▸ hov0) (hJ1 ▸ hlen_iff) i hi' hpos0
          simp only [lenFinal, hi', ↓reduceIte]; omega) alt halt hk
      omega
    · have hnoD : ∀ i < tk.elems, D i = false := fun i hi => by
        cases hD : D i
        · rfl
        · exact absurd (hdummy_K2 ⟨i, hi, hD⟩) hK2eq
      have hf01 : ∀ i < tk.elems, freq1 i = freq0 i := fun i hi => by rw [hfreq1_def i hi, hnoD i hi]; rfl
      have hlen15 : ∀ i ≤ maxCode, lenFinal i ≤ 15 := fun i hi => by
        have := (hlen_rd i hi).1; simp only [lenFinal, hi, ↓reduceIte]; omega
      rw [hml15] at hC' hov0 hblF hmonoL
      exact nearOpt_two_of_mergeHist hhist hK2 hmc_lt hhm_def hS' hC' (mkClamped_spec hS')
        (fun q hq1 hq2 => by rw [hH_eq q (by omega) (by omega), hHf, ite_eq_right (by omega)])
        (by rw [hH_eq hm (Nat.le_refl _) (by omega), hHf, ite_eq_left rfl])
        (fun u hu hnz => by
          obtain ⟨q, hq1, hq2, hq⟩ := (hleaf_iff u hu).mpr (by rw [← hfw u (by omega)]; exact hnz)
          exact ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).trans hq⟩)
        (fun q hq1 hq2 hql => by
          rw [hfw _ (by omega)]
          exact (hleaf_iff _ hql).mp ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).symm⟩)
        hblF hbl0
        (fun b hb1 hb15 => by
          rw [← hcnt_eq b hb1 hb15, countBefore_eq_rs]
          exact rs_congr (fun i hi => by simp only [lenFinal, show i ≤ maxCode by omega, ↓reduceIte]))
        hlen15
        (fun i hi => by simp only [lenFinal, hi, ↓reduceIte]; exact hlen_iff i hi)
        (fun hz i hi hq => by simp only [lenFinal, hi, ↓reduceIte]; exact hov0 hz i hi hq)
        (fun hp q1 q2 h1 h2 h3 h4 h5 => by
          simp only [lenFinal, h4, h5, ↓reduceIte]; exact hmonoL hp q1 q2 h1 h2 h3 h4 h5)
        (fun u hu => by rw [hfw u (by omega), hf01 u (by omega)])
        (fun u hu1 hu2 => (hhi_zero u hu1 hu2).1) hW alt halt hk
  · refine kraft_of_counts (c := blFinal) (fun i hi => ?_) (fun b hb1 hb15 => ?_) hkc15
    · by_cases hi' : i ≤ maxCode
      · have := (hlen_rd i hi').1; have := htk_b.2.2.2.2.2.2.2.2.1
        simp only [lenFinal, hi', ↓reduceIte]; omega
      · simp only [lenFinal, hi', ↓reduceIte]; omega
    · rw [countBefore_eq_rs, ← hcnt_eq b hb1 hb15, countBefore_eq_rs]
      have htail : ∀ i, maxCode < i → lenFinal i = 0 := fun i hi => by
        simp only [lenFinal, show ¬ i ≤ maxCode by omega, ↓reduceIte]
      have e1 := rs_split (fun i => if lenFinal i = b then 1 else 0) (maxCode + 1) (tk.elems - (maxCode + 1))
      rw [Nat.add_sub_cancel' (show maxCode + 1 ≤ tk.elems by omega)] at e1
      have e2 : rs (fun i => (fun i => if lenFinal i = b then 1 else 0) (maxCode + 1 + i))
          (tk.elems - (maxCode + 1)) = 0 := rs_eq_zero (fun i _ => by
        show (if lenFinal (maxCode + 1 + i) = b then 1 else 0) = 0
        rw [htail _ (by omega)]; exact ite_eq_right (by omega))
      have e3 : rs (fun i => if lenFinal i = b then 1 else 0) (maxCode + 1) =
          rs (fun i => if lenFinal0 i = b then 1 else 0) (maxCode + 1) :=
        rs_congr (fun i hi => by simp only [lenFinal, show i ≤ maxCode by omega, ↓reduceIte])
      rw [e2, Nat.add_zero, e3] at e1
      exact e1
  · -- named tree facts (`Zlib.Proof.Math.HuffFib.HfFacts`)
    have hDof : ∀ i < tk.elems, freq0 i = 0 → lenFinal i ≠ 0 → i ≤ maxCode ∧ D i = true := by
      intro i hi hf0 hl
      have hic : i ≤ maxCode := by
        apply Classical.byContradiction; intro hc; exact hl (by simp only [lenFinal, hc, ↓reduceIte])
      have hf1 := (hlen_iff_f1 i hic).mpr (by omega)
      rw [hfreq1_def i hi] at hf1
      cases hDi : D i
      · rw [hDi] at hf1; simp only [Bool.false_eq_true, ↓reduceIte] at hf1; exact absurd hf0 hf1
      · exact ⟨hic, rfl⟩
    refine ⟨fun i hi hf0 hl => ?_, fun ⟨i0, hi0, hf00, hl0⟩ i hi => ?_, fun hml15 hW => ?_, ?_⟩
    · obtain ⟨_, hDi⟩ := hDof i hi hf0 hl
      have := (hD_prop i hi hDi).2.1; omega
    · obtain ⟨_, hD0⟩ := hDof i0 hi0 hf00 hl0
      by_cases hic : i ≤ maxCode
      · by_cases hz : lenFinal i = 0
        · omega
        · have := hdummy_len1 ⟨i0, hi0, hD0⟩ i hic (by omega); omega
      · simp only [lenFinal, hic, ↓reduceIte]; omega
    · by_cases hK2eq : K = 2
      · have hJ1 : K - 1 = 1 := by omega
        have hle1 : ∀ i < tk.elems, lenFinal i ≠ 0 → lenFinal i = 1 := by
          intro i hi hl
          have hi' : i ≤ maxCode := by
            apply Classical.byContradiction; intro hc; exact hl (by simp only [lenFinal, hc, ↓reduceIte])
          have hpos0 : 1 ≤ lenFinal0 i := by
            have : lenFinal i ≠ 0 := hl; simp only [lenFinal, hi', ↓reduceIte] at this; omega
          have := lenFinal_eq_one_of_J1 (hJ1 ▸ hS') (hJ1 ▸ hC') (hJ1 ▸ hov0) (hJ1 ▸ hlen_iff) i hi' hpos0
          simp only [lenFinal, hi', ↓reduceIte]; omega
        refine ⟨fun i hi hl => ?_, fun i hi j hj hli hlj hlt => ?_⟩
        · rw [hle1 i hi hl]; have : fib (1 + 2) = 2 := by decide
          omega
        · have := hle1 i hi hli; have := hle1 j hj hlj; omega
      · have hnoD : ∀ i < tk.elems, D i = false := fun i hi => by
          cases hD : D i
          · rfl
          · exact absurd (hdummy_K2 ⟨i, hi, hD⟩) hK2eq
        have hf01 : ∀ i < tk.elems, freq1 i = freq0 i := fun i hi => by rw [hfreq1_def i hi, hnoD i hi]; rfl
        rw [hml15] at hC' hov0
        have hHS : HEAP_SIZE = 573 := rfl
        obtain ⟨P, hP, hPinj, hcov, hpos, hH⟩ :=
          Zlib.Proof.Math.HuffFib.hf_huffLen_of_mergeHist (f := freq0) (len := lenFinal)
            hhist hK2 hmc_lt hhm_def hS' hC'
            (fun q hq1 hq2 => by rw [hH_eq q (by omega) (by omega), hHf, ite_eq_right (by omega)])
            (by rw [hH_eq hm (Nat.le_refl _) (by omega), hHf, ite_eq_left rfl])
            (fun u hu hnz => by
              obtain ⟨q, hq1, hq2, hq⟩ := (hleaf_iff u hu).mpr (by rw [← hfw u (by omega)]; exact hnz)
              exact ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).trans hq⟩)
            (fun hz i hi hq => by simp only [lenFinal, hi, ↓reduceIte]; exact hov0 hz i hi hq)
            (fun u hu => by rw [hfw u (by omega), hf01 u (by omega)])
            (fun u hu1 hu2 => (hhi_zero u hu1 hu2).1) hW
        have hsupp : ∀ v < tk.elems, lenFinal v ≠ 0 → freq0 v ≠ 0 := fun v hv hl => by
          have hvc : v ≤ maxCode := by
            apply Classical.byContradiction; intro hc; exact hl (by simp only [lenFinal, hc, ↓reduceIte])
          have := (hlen_iff_f1 v hvc).mpr (by omega)
          rwa [hf01 v hv] at this
        exact ⟨Zlib.Proof.Math.HuffFib.hf_fibDepth_of_huffLen hP hPinj hcov hpos hsupp hH,
          Zlib.Proof.Math.HuffFib.hf_fibWeight_of_huffLen hcov hpos hsupp hH⟩
    · obtain ⟨Hc, _, _, hl1, _⟩ := hhist
      obtain ⟨hle, hnz⟩ := hl1 1 (Nat.le_refl _) (by omega)
      have hp := (hlen_iff_f1 _ hle).mp (by rw [← hfw _ (by omega)]; exact hnz)
      exact ⟨Hc 0 1, by omega, by omega⟩
  · -- pure model of the final lengths (`Zlib.Proof.Math.HuffFib.HfLimModel`)
    intro hW
    have hHS : HEAP_SIZE = 573 := rfl
    have hmlb : 1 ≤ tk.maxLen ∧ tk.maxLen ≤ 15 := by cases tk <;> decide
    by_cases hK2eq : K = 2
    · have hJ1 : K - 1 = 1 := by omega
      refine Or.inl (fun i hi hnz => ?_)
      have hi' : i ≤ maxCode := by
        apply Classical.byContradiction; intro hc; exact hnz (hhi_zero i (by omega) hi).1
      have hpos : 1 ≤ lenFinal i := (hlen_iff_f1 i hi').mp (by rw [hfreq1_def i hi]; cases D i <;> simp [hnz])
      have hpos0 : 1 ≤ lenFinal0 i := by simpa [lenFinal, hi'] using hpos
      have := lenFinal_eq_one_of_J1 (hJ1 ▸ hS') (hJ1 ▸ hC') (hJ1 ▸ hov0) (hJ1 ▸ hlen_iff) i hi' hpos0
      simp only [lenFinal, hi', ↓reduceIte]; omega
    · have hnoD : ∀ i < tk.elems, D i = false := fun i hi => by
        cases hD : D i
        · rfl
        · exact absurd (hdummy_K2 ⟨i, hi, hD⟩) hK2eq
      have hf01 : ∀ i < tk.elems, freq1 i = freq0 i := fun i hi => by rw [hfreq1_def i hi, hnoD i hi]; rfl
      refine Or.inr (Zlib.Proof.Math.HuffFib.hf_limModelCore_of_mergeHist hmlb.1 hhist hK2 hmc_lt hhm_def hS' hC'
        (mkClamped_spec hS')
        (fun q hq1 hq2 => by rw [hH_eq q (by omega) (by omega), hHf, ite_eq_right (by omega)])
        (by rw [hH_eq hm (Nat.le_refl _) (by omega), hHf, ite_eq_left rfl])
        (fun u hu hnz => by
          obtain ⟨q, hq1, hq2, hq⟩ := (hleaf_iff u hu).mpr (by rw [← hfw u (by omega)]; exact hnz)
          exact ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).trans hq⟩)
        (fun q hq1 hq2 hql => by
          rw [hfw _ (by omega)]
          exact (hleaf_iff _ hql).mp ⟨q, hq1, hq2, (hH_eq q (by omega) hq2).symm⟩)
        hblF hbl0
        (fun b hb1 hbL => by
          rw [← hcnt_eq b hb1 (by omega), countBefore_eq_rs]
          exact rs_congr (fun i hi => by simp only [lenFinal, show i ≤ maxCode by omega, ↓reduceIte]))
        (fun i hi => by have := (hlen_rd i hi).1; simp only [lenFinal, hi, ↓reduceIte]; omega)
        (fun i hi => by simp only [lenFinal, hi, ↓reduceIte]; exact hlen_iff i hi)
        (fun hz i hi hq => by simp only [lenFinal, hi, ↓reduceIte]; exact hov0 hz i hi hq)
        (fun hp q1 q2 h1 h2 h3 h4 h5 => by
          simp only [lenFinal, h4, h5, ↓reduceIte]; exact hmonoL hp q1 q2 h1 h2 h3 h4 h5)
        (fun u hu => by rw [hfw u (by omega), hf01 u (by omega)])
        (fun u hu1 hu2 => (hhi_zero u hu1 hu2).1) hW)

theorem buildTree_after_loop3_vc {prog : Prog} {gEnv : Env} {m0 m mL3 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblk sblkL3 : Block} {tk : TreeKind}
    {K maxCode : Nat} {freq0 freq1 Hcur Hhi fw : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal r_n r_m : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fgb : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_bitlen (GenBitlenPre prog) (GenBitlenPost prog))
    (fgc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog))
    (hctr_gb : contracts "gen_bitlen" = some fgb.spec.toCallContract) (hctr_gc : contracts "gen_codes" = some fgc.spec.toCallContract)
    (hsb0 : m.blocks stBid = some sblk) (hsrw0 : sblk.perm = .rw)
    (hsbL3 : mL3.blocks stBid = some sblkL3) (hsrwL3 : sblkL3.perm = .rw) (hsszL3 : 5968 ≤ sblkL3.size) (hsbaL3 : sblkL3.baseAddr.toNat % 8 = 0)
    (htd0 : TreeDescMemOk prog m stBid tk)
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0 : ∀ i < tk.elems, freq0 i < 65536 ∧ Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hmc1 : 1 ≤ maxCode) (hms : MergeState tk maxCode freq1 K (K - 1) Hcur Hhi)
    (hfreq1_def : ∀ i < tk.elems, freq1 i = if D i then 1 else freq0 i)
    (hD_prop : ∀ i < tk.elems, D i = true → i ≤ maxCode ∧ i < 3 ∧ freq0 i = 0)
    (hhi_zero : ∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ D i = false)
    (hdummy_K2 : (∃ i < tk.elems, D i = true) → K = 2) (hbm0_L3 : BlkMut m mL3 stBid (BuildTreeModByte tk))
    (hmc_rd : Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhl_rd : Sem.readVal prog.tags mL3 stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)))
    (hhm_rd : Sem.readVal prog.tags mL3 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * (K - 1)))))
    (hH1_rd : Sem.readVal prog.tags mL3 stBid 3012 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))))
    (hHhi_rd : ∀ q, 573 - 2 * (K - 1) ≤ q → q < 573 →
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hhi q))) ∧
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * Hhi q + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_el : ∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfreq1_rd : ∀ i ≤ maxCode, freq1 i < 65536 ∧ Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq1 i))))
    (hfcdl_L3 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mL3 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_L3 : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags mL3 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hopt_L3 : Sem.readVal prog.tags mL3 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems)))
    (hstat_L3 : Sem.readVal prog.tags mL3 stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64)))
    (hhist : MergeHist tk.elems maxCode K (K - 1) fw Hcur Hhi)
    (hfw : ∀ u < tk.elems, fw u = freq1 u) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
      { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := buildTreeRegs stBid tk stVal r_n r_m
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (K - 1)))),
        stack := [], mem := mL3, os := os }
      ((buildTreeStmts prog).drop 13) := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hH_sz : HEAP_SIZE = 573 := rfl
  have hK2 := hms.K2; have hKle := hms.Kle; have hmc_lt := hms.mc_lt
  let J := K - 1
  let hm := 573 - 2 * J - 1
  have ⟨hS, hleaf_iff⟩ := mergeState_to_pshape hms
  have hroot_lt : Hcur 1 < 573 := by rw [hms.root_at_end rfl]; omega
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_heap_preDec_write (hm := 573 - 2 * J) (valN := Hcur 1)
    h.prog_tags_eq rfl hsbL3 hsrwL3 hsszL3 hsbaL3 (by omega) (by omega) hroot_lt
    (by rw [show ((573 - 2 * J : Nat) : Int) = 573 - 2 * ((K : Int) - 1) by dsimp only [J]; omega]; exact hhm_rd) ?_ ?_
  · intro m1 sblk1 hsb1 hbm1
    dsimp only at hbm1 ⊢
    have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
    have hH1_m1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * 1)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))) :=
      (hbm1.readVal_nat_unchanged hsbL3 (by omega) (by rw [hsz4]; intro j hj; omega)).trans hH1_rd
    rw [vcExprR_index_mk, vcExprR_arrow_mk, vcExprR_var_mk,
      show (buildTreeRegs stBid tk stVal r_n r_m
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((tk.elems : Int).add ((K : Int) - 1))))).lookup "s" =
        some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) from rfl,
      vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    have hfl_hp : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "heap" =
        some (3008, .array (.int .i32) (some 573)) := by
      unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
      exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_heap).1
    dsimp only [CTy.decay, CTy.unqual]; rw [hfl_hp]
    dsimp only [vcReadHeapPlace, CTy.unqual, CTy.decay]
    rw [show Int64.ofInt ((0 : Int64).toInt + ((3008 : Nat) : Int)) = Int64.ofNat 3008 from rfl]
    rw [vcExprR_lit_mk]; dsimp only [CTy.unqual]
    have hvi1 : Sem.valAsInt? (Sem.ofIntCast .i32 1) = some (.i32, 1) := rfl
    rw [hvi1]
    obtain ⟨w1, hw1, hmeta1, _⟩ := hbm1.blkRel sblkL3 hsbL3
    rw [hsb1, Option.some.injEq] at hw1; subst w1
    have hptr1 : Sem.evalPtrAdd zlibPointerConfig prog.tags m1 (.ptr stBid (Int64.ofNat 3008)) (.int .i32) 1 =
        some (.ptr stBid (Int64.ofNat 3012)) := by
      unfold Sem.evalPtrAdd
      have hzf : (((1 : Int) == 0) && zlibPointerConfig.allowAddZeroAny) = false := rfl
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hsb1, hsz4, bind, Option.bind, guard, pure, Pure.pure]
      rw [show (Int64.ofNat 3008).toInt = 3008 from rfl, hmeta1.sizeEq, show max (1 : Int) ((4 : Nat) : Int) = 4 by decide]
      simp only [decide_eq_true (by omega : (0 : Int) ≤ 3008 + 1 * 4),
        decide_eq_true (by omega : 3008 + (1 : Int) * 4 ≤ (sblkL3.size : Int)), Bool.and_self, ↓reduceIte]; rfl
    dsimp only; rw [hptr1]
    dsimp only [CTy.unqual, isNonAggRvalTy]
    refine ⟨rfl, ⟨sblk1, hsb1⟩, (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; dsimp only; rw [hsz4]; exact Or.inr (Or.inr (by decide))), ?_⟩
    rw [show Int64.ofNat 3012 = Int64.ofNat (3008 + 4 * 1) from rfl, hH1_m1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  intro mA mB hbm_hm hhm_B hbm_hr hhr_B
  dsimp only
  have hbm_L3_B : BlkMut mL3 mB stBid (fun off => (3008 + 4 * hm ≤ off ∧ off < 3008 + 4 * hm + 4) ∨ (5304 ≤ off ∧ off < 5308)) :=
    (hbm_hm.trans hbm_hr).mono (fun _ hi => by rcases hi with h1 | h2; exact Or.inr h1; exact Or.inl h2)
  obtain ⟨sblkB, hsbB, hmetaB, _⟩ := hbm_L3_B.blkRel sblkL3 hsbL3
  have hsrwB : sblkB.perm = .rw := hmetaB.permEq.symm.trans hsrwL3
  have hsszB : 5968 ≤ sblkB.size := by rw [hmetaB.sizeEq]; exact hsszL3
  have hsbaB : sblkB.baseAddr.toNat % 8 = 0 := by rw [hmetaB.baseAddrEq]; exact hsbaL3
  have hbm0_B : BlkMut m mB stBid (BuildTreeModByte tk) :=
    (hbm0_L3.trans hbm_L3_B).mono (fun _ hi => by
      rcases hi with h0 | (h1 | h2)
      · exact h0
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have htdB : TreeDescMemOk prog mB stBid tk :=
    htd0.congr_stBlk hbm0_B.otherEq (fun blk hb => by rw [hsb0, Option.some.injEq] at hb; subst hb; exact hsrw0)
      (hbm0_B.readVal_nat_unchanged hsb0 (by omega)
        (by rw [sizeofTy_ptr]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
      (hbm0_B.readVal_nat_unchanged hsb0 (by omega)
        (by rw [sizeofTy_ptr]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gen_bitlen ?_
  dsimp only [CTy.unqual]; rw [hctr_gb]; dsimp only [CallSpec.toCallContract]
  refine ⟨fgb.sym_eq, fgb.retTy_eq.symm, by rw [fgb.paramTys_eq], fgb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  unfold vcCast vcPureCast?
  simp only [show ∀ t : CTy, t.ptr.unqual.isVoid = false from fun _ => rfl, Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.unqual, CTy.intKind?]
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco_gb : Sem.coerceCallArgs mB fgb.spec.paramTys fgb.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat tk.descOff), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s")))] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] := by
    unfold Sem.coerceCallArgs
    rw [fgb.paramTys_eq, fgb.variadic_eq]
    dsimp only [treesTU_fn_gen_bitlen, List.map, List.length, guard,
      List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux,
      Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  rw [hco_gb]; dsimp only; rw [fgb.pre_eq]
  let Hfinal := fun q => if q = hm then Hcur 1 else Hhi q
  have hmc_B : Sem.readVal prog.tags mB stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) :=
    (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans hmc_rd
  obtain ⟨sblkA_hm, hsbA_hm, _⟩ := hbm_hm.blkRel sblkL3 hsbL3
  have hhm_mB : Sem.readVal prog.tags mB stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits hm)) :=
    (hbm_hr.readVal_nat_unchanged (off := 5304) hsbA_hm
      (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhm_B
  have hopt_B : Sem.readVal prog.tags mB stBid 5912 (.int .u64) = _ :=
    (hbm_L3_B.readVal_nat_unchanged (off := 5912) hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans hopt_L3
  have hstat_B : Sem.readVal prog.tags mB stBid 5920 (.int .u64) = _ :=
    (hbm_L3_B.readVal_nat_unchanged (off := 5920) hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans hstat_L3
  refine ⟨⟨stBid, sblkB, tk, hm, J, maxCode, Hfinal, freq1, _, _,
    rfl, hsbB, hsrwB, hsszB, hsbaB, htdB, hS, hmc_B, hhm_mB, hopt_B, hstat_B,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq1 hq2; rw [hH_sz] at hq2
    by_cases eq_hm : q = hm
    · subst eq_hm; simp only [Hfinal, ↓reduceIte]; exact hhr_B
    · simp only [Hfinal, eq_hm, ↓reduceIte]
      exact (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
        (hHhi_rd q (by omega) hq2).1
  · intro q hq1 hq2; rw [hH_sz] at hq2
    have hq_cap : Hfinal q < tk.treeCap := hS.lt_treeCap (by omega) hq2
    simp only [Hfinal, show q ≠ hm by omega, ↓reduceIte] at hq_cap ⊢
    exact (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
      (hHhi_rd q (by omega) hq2).2
  · intro i hi hnot
    have hfz : freq1 i = 0 := by
      apply Classical.byContradiction; intro hnz; exact hnot ((hleaf_iff i hi).mpr hnz)
    exact (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
      (hzero_el i (by omega) hfz)
  · intro i hi
    exact ⟨(hfreq1_rd i hi).1, (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
      (hfreq1_rd i hi).2⟩
  · intro i hi
    obtain ⟨_, dl, _, hdl⟩ := hfcdl_L3 i hi
    exact ⟨dl, (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans hdl⟩
  intro rv_gb mC osC hpost_gb
  rw [fgb.post_eq] at hpost_gb
  rcases hpost_gb with ⟨rfl, hosC, stBid', tk', hm', J', maxCode', H', freq', optB', staticB',
    cl, blFinal, lenFinal0, harg_gb, hmc_B', hhm_B', hopt_B', hstat_B', hH_B', hfr_B',
    hS', hC', hblF, hbm_BC, hbl0, _, _, hkc15, hbl_rd, hlen_rd, hlen_iff, hdl_C,
    hcnt_eq, hov0, hmonoL, hopt_C, hstat_C⟩
  subst osC
  injection harg_gb with h1 t1; injection t1 with h2 _
  injection h1 with hsb_eq _; subst stBid'
  injection h2 with _ hd_eq
  have htk_eq : tk' = tk := by
    have hti := congrArg Int64.toInt hd_eq
    have b' := tk'.bounds
    rw [TreesBuild.int64_ofNat_toInt tk'.descOff (by omega), TreesBuild.int64_ofNat_toInt tk.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  subst tk'
  have hmc_eq : maxCode' = maxCode := by
    have := hS'.maxc_lt
    have heq := hmc_B'.symm.trans hmc_B; injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst maxCode'
  have hhm_eq' : hm' = hm := by
    have := hS'.hm_eq; have := hS'.J1
    have heq := hhm_B'.symm.trans hhm_mB; injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst hm'
  have hJ_eq : J' = J := by have := hS'.hm_eq; have := hS.hm_eq; omega
  subst J'
  have hoptB_eq : optB' = optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems := by
    have heq := hopt_B'.symm.trans hopt_B; injection heq with hv; injection hv
  subst optB'
  have hstatB_eq : staticB' = staticLen0 - if tk.hasStatic then
      rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64 := by
    have heq := hstat_B'.symm.trans hstat_B; injection heq with hv; injection hv
  subst staticB'
  have hH_eq : ∀ q, hm ≤ q → q < HEAP_SIZE → H' q = Hfinal q := by
    intro q hq1 hq2
    have := hS'.lt_treeCap hq1 hq2
    have hHf_lt : Hfinal q < 573 := by
      have h0 := hS.lt_treeCap hq1 hq2; dsimp only [Hfinal, hm, J] at h0 ⊢; omega
    have hHfin_B : Sem.readVal prog.tags mB stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hfinal q))) := by
      rw [hH_sz] at hq2
      by_cases eq_hm : q = hm
      · rw [eq_hm]; simp only [Hfinal, ↓reduceIte]; exact hhr_B
      · simp only [Hfinal, eq_hm, ↓reduceIte]
        exact (hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
          (hHhi_rd q (by omega) hq2).1
    have heq := (hH_B' q hq1 hq2).symm.trans hHfin_B
    injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  have hfr_eq : ∀ i ≤ maxCode, freq' i = freq1 i := by
    intro i hi
    have heq := (hfr_B' i hi).2.symm.trans
      ((hbm_L3_B.readVal_nat_unchanged hsbL3 (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans
        (hfreq1_rd i hi).2)
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (hfr_B' i hi).1, Nat.mod_eq_of_lt (hfreq1_rd i hi).1] at htn; exact htn
  obtain ⟨sblkC, hsbC, hmetaC, _⟩ := hbm_BC.blkRel sblkB hsbB
  have hgc := buildTree_tail_genCodes_vc (os := os) (stVal := stVal) (r_n := r_n) (r_m := r_m) (r0Len := r0Len)
    h userExt fgc hctr_gc hsbL3 hsbB hsbC (hmetaC.permEq.symm.trans hsrwB)
    (by rw [hmetaC.sizeEq]; exact hsszB) (by rw [hmetaC.baseAddrEq]; exact hsbaB)
    hopt0 hstat0 hfreq0 hK2 hKle hmc1 hmc_lt rfl hleaf_iff hS' hC'
    hfreq1_def hD_prop hhi_zero hdummy_K2 hbm0_B hbm_L3_B hbm_BC
    hmc_B hhl_rd hhm_mB hzero_el hfcdl_L3 hdep_L3 hH_eq hfr_eq
    hbl0 hkc15 hbl_rd hlen_rd hlen_iff hdl_C hcnt_eq hov0 hopt_C hstat_C hhist (fun _ => rfl) hfw hblF hmonoL
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop] at hgc
  exact hgc

/-! ## 2. Loop 3 (`do { pqremove; ... } while (s->heap_len >= 2)`) -/

private def Loop3StepPost (prog : Prog) (mS0 : Mem) (os : OSState) (stBid : BlockId) (tk : TreeKind)
    (K maxCode a : Nat) (freq1 Hcur Hhi Hmid : Nat → Nat) (stVal : Val)
    (afterBody : SymState → Prop) : Prop :=
  ∀ (mEnd : Mem) (Hnext freqNext depNext : Nat → Nat),
    MergeState tk maxCode freq1 K (a + 1) Hnext
      (fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q) →
    HeapOK (smallerNat freqNext depNext) Hnext (K - (a + 1)) 0 →
    BlkMut mS0 mEnd stBid (fun off =>
      (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)) →
    Sem.readVal prog.tags mEnd stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - (a + 1)))) →
    Sem.readVal prog.tags mEnd stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * (a + 1)))) →
    (∀ i, 1 ≤ i → i ≤ K - (a + 1) →
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hnext i)))) →
    (∀ q, 573 - 2 * (a + 1) ≤ q → q < 573 →
      let Hhi' := fun r => if r = 572 - 2 * a then Hcur 1 else if r = 571 - 2 * a then Hmid 1 else Hhi r
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hhi' q))) ∧
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * Hhi' q + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q)))) →
    (∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16)) →
    (∀ u < tk.elems + (a + 1), freqNext u < 65536 ∧
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freqNext u)))) →
    (∀ u < tk.elems, freqNext u = freq1 u) →
    (∀ u < tk.elems + (a + 1), depNext u < 256 ∧
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (5308 + u)) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 (depNext u)))) →
    (∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) →
    (∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags mEnd stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) →
    MergeHist tk.elems maxCode K (a + 1) freqNext Hnext
      (fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q) →
    afterBody {
      regs := buildTreeRegs stBid tk stVal
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (a + 1))))
      stack := []
      mem := mEnd
      os := os }

/-- Final statement of Loop 3 body: `pqdownheap(s, tree, SMALLEST);` + invariant re-assembly. -/
private theorem buildTree_loop3_finish_vc {prog : Prog} {gEnv : Env} {m0 mS0 mP mQ mR mS mT mU : Mem}
    {os0 os : OSState} {contracts : ContractEnv} {afterBody : SymState → Prop}
    {stBid : BlockId} {sblkP sblkQ sblkR sblkT sblkU : Block} {tk : TreeKind}
    {K maxCode a newFreq newDep : Nat}
    {freq1 freqCur freqNext depNext Hcur Hhi Hmid : Nat → Nat} {stVal : Val}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hsbP : mP.blocks stBid = some sblkP) (hsbQ : mQ.blocks stBid = some sblkQ)
    (hsbR : mR.blocks stBid = some sblkR) (hsbT : mT.blocks stBid = some sblkT)
    (hsbU : mU.blocks stBid = some sblkU) (hsrwU : sblkU.perm = .rw)
    (hsszU : 5968 ≤ sblkU.size) (hsbaU : sblkU.baseAddr.toNat % 8 = 0)
    (ha_lt : a < K - 1) (hms : MergeState tk maxCode freq1 K a Hcur Hhi)
    (hp1 : PermOn Hmid (fun i => if i = 1 then Hcur (K - a) else Hcur i) (K - a - 1))
    (hmid_lt_0 : ∀ i, 1 ≤ i → i ≤ K - a - 1 → Hmid i < tk.elems + a)
    (hok_mid_next : HeapOK (smallerNat freqNext depNext) Hmid (K - a - 1) 0)
    (hfn_def : ∀ u, freqNext u = if u = tk.elems + a then newFreq else freqCur u)
    (hbm_S0_P : BlkMut mS0 mP stBid (fun off => (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)))
    (hbm_fr : BlkMut mP mQ stBid (fun off => tk.treeOff + 4 * (tk.elems + a) ≤ off ∧ off < tk.treeOff + 4 * (tk.elems + a) + 2))
    (hbm_dp : BlkMut mQ mR stBid (fun off => 5308 + 1 * (tk.elems + a) ≤ off ∧ off < 5308 + 1 * (tk.elems + a) + IntKind.u8.bytes))
    (hbm_dm : BlkMut mR mS stBid (fun off => tk.treeOff + 4 * Hmid 1 + 2 ≤ off ∧ off < tk.treeOff + 4 * Hmid 1 + 4))
    (hbm_dn : BlkMut mS mT stBid (fun off => tk.treeOff + 4 * Hcur 1 + 2 ≤ off ∧ off < tk.treeOff + 4 * Hcur 1 + 4))
    (hbm_h1 : BlkMut mT mU stBid (fun off => 3012 ≤ off ∧ off < 3016))
    (hrd_fr : Sem.readVal prog.tags mQ stBid (Int64.ofNat (tk.treeOff + 4 * (tk.elems + a))) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 newFreq)))
    (hrd_dp : Sem.readVal prog.tags mR stBid (Int64.ofNat (5308 + 1 * (tk.elems + a))) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 newDep)))
    (hrd_dm : Sem.readVal prog.tags mS stBid (Int64.ofNat (tk.treeOff + 4 * Hmid 1 + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (tk.elems + a))))
    (hrd_dn : Sem.readVal prog.tags mT stBid (Int64.ofNat (tk.treeOff + 4 * Hcur 1 + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (tk.elems + a))))
    (hrd_h1 : Sem.readVal prog.tags mU stBid 3012 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))))
    (hhl_P : Sem.readVal prog.tags mP stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - a - 1))))
    (hhm_P : Sem.readVal prog.tags mP stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * (a + 1)))))
    (hHmid_P : ∀ i, 1 ≤ i → i ≤ K - a - 1 → Sem.readVal prog.tags mP stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid i))))
    (hHhi_P : ∀ q, 573 - 2 * (a + 1) ≤ q → q < 573 →
      Sem.readVal prog.tags mP stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q))))
    (hdad_P : ∀ q, 573 - 2 * a ≤ q → q < 573 → Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * Hhi q + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_P : ∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfreq_U : ∀ u < tk.elems + (a + 1), freqNext u < 65536 ∧ Sem.readVal prog.tags mU stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freqNext u))))
    (hfreq_eq1 : ∀ u < tk.elems, freqCur u = freq1 u)
    (hdep_U : ∀ u < tk.elems + (a + 1), depNext u < 256 ∧ Sem.readVal prog.tags mU stBid (Int64.ofNat (5308 + u)) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 (depNext u))))
    (hfcdl_P : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_all_P : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags mP stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hk_after : Loop3StepPost prog mS0 os stBid tk K maxCode a freq1 Hcur Hhi Hmid stVal afterBody)
    (hhist : MergeHist tk.elems maxCode K a freqCur Hcur Hhi)
    (hmin_cur : ∀ i, 1 ≤ i → i ≤ K - a → freqCur (Hcur 1) ≤ freqCur (Hcur i))
    (hnew : newFreq = (freqCur (Hcur 1) + freqCur (Hmid 1)) % 65536) :
    match annStmtAt (buildTreeStmts prog) 12 with
    | .doWhileLoop (.block bodyStmts) _ _ _ =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
        { normal := fun s' => afterBody (s'.exitBlock 9 0),
          onBreak := ob, onContinue := fun s' => afterBody (s'.exitBlock 9 0), onReturn := oret, onGoto := og }
        { regs := buildTreeRegs stBid tk stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (a + 1)))),
          stack := [], mem := mU, os := os }
        (bodyStmts.drop 8)
    | _ => True := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hK2 := hms.K2; have hKle := hms.Kle; have hmc_lt := hms.mc_lt
  have hn_lt : Hcur 1 < tk.elems + a := hms.cur_lt (Nat.le_refl _) (by omega)
  have hm_lt : Hmid 1 < tk.elems + a := hmid_lt_0 1 (Nat.le_refl _) (by omega)
  obtain ⟨sblkS, hsbS, _⟩ := hbm_dm.blkRel sblkR hsbR
  let Hpop2 : Nat → Nat := fun i => if i = 1 then tk.elems + a else Hmid i
  have hbm_PU := (((hbm_fr.trans hbm_dp).trans hbm_dm).trans hbm_dn).trans hbm_h1
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop, annStmtAt]
  intro ob oret og
  rw [show Int.add (tk.elems : Int) (Int.add (a : Int) 1) = (tk.elems : Int) + ((a : Int) + 1) from rfl]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcD_call_pqdownheap (k0 := 1) (heapLen := K - a - 1) (treeN := tk.elems + (a + 1))
    (H0 := Hpop2) (freq := freqNext) (dep := depNext)
    h userExt fpq hctr_pq rfl rfl rfl rfl hsbU hsrwU hsszU hsbaU (by omega) (by omega) (by omega) (by omega)
    ((hbm_PU.readVal_nat_unchanged (off := 5300) hsbP (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans
      (by rw [show ((K - a - 1 : Nat) : Int) = (K : Int) - (a : Int) - 1 by omega]; exact hhl_P))
    (fun i hi1 hi2 => by
      by_cases ei : i = 1
      · subst ei; simp only [Hpop2, ↓reduceIte]; exact ⟨by omega, hrd_h1⟩
      · simp only [Hpop2, ei, ↓reduceIte]
        have hi_lt := hmid_lt_0 i hi1 hi2
        exact ⟨by omega, (hbm_PU.readVal_nat_unchanged hsbP (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hHmid_P i hi1 hi2)⟩)
    hfreq_U hdep_U
    (heapOK_replace_root hok_mid_next (Nat.le_refl _) (fun i hi2 _ => by simp [Hpop2, show i ≠ 1 by omega]))
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
  intro mEnd Hnext hbm_pq hp2 hok_end hHnext_rd
  dsimp only [buildTreeRegs, SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self,
    List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  have ⟨_, _, hms_next⟩ := mergeState_step hms ha_lt hp1 hp2
  have hbm_PE := hbm_PU.trans hbm_pq
  have hbm_S0_End : BlkMut mS0 mEnd stBid (fun off =>
      (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)) :=
    (hbm_S0_P.trans hbm_PE).mono (fun _ hi => by
      rcases hi with h0 | (((((h1 | h2) | h3) | h4) | h5) | ⟨k, hk1, hk2, h6, h7⟩)
      · exact h0
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by simp only [Nat.one_mul] at h2; omega, by simp only [Nat.one_mul, IntKind.bytes, IntKind.bits] at h2; omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩)
  have hlen_eq' : K - a - 1 = K - (a + 1) := by omega
  refine hk_after mEnd Hnext freqNext depNext hms_next (hlen_eq' ▸ hok_end) hbm_S0_End
    ((hbm_PE.readVal_nat_unchanged (off := 5300) hsbP (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans
      (by rw [show (K : Int) - ((a : Int) + 1) = (K : Int) - (a : Int) - 1 by omega]; exact hhl_P))
    ((hbm_PE.readVal_nat_unchanged (off := 5304) hsbP (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hhm_P)
    (fun i hi1 hi2 => (hHnext_rd i hi1 (by omega)).2)
    ?_ ?_
    (fun u hu => ⟨(hfreq_U u hu).1, (hbm_pq.readVal_nat_unchanged hsbU (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, _, _, _, _⟩; omega)).trans (hfreq_U u hu).2⟩)
    (fun u hu => by rw [hfn_def]; simp only [show u ≠ tk.elems + a by omega, ↓reduceIte]; exact hfreq_eq1 u hu)
    (fun u hu => ⟨(hdep_U u hu).1, (hbm_pq.readVal_nat_unchanged hsbU (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj ⟨k, _, _, _, _⟩; omega)).trans (hdep_U u hu).2⟩)
    ?_ ?_ ?_
  · intro q hq1 hq2
    have hHhi_cast : Sem.readVal prog.tags mP stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits
          ((if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q : Nat) : Int))) := by
      rw [show ((if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q : Nat) : Int) =
        (if q = 572 - 2 * a then (Hcur 1 : Int) else if q = 571 - 2 * a then (Hmid 1 : Int) else (Hhi q : Int)) by
        split
        · rfl
        · split <;> rfl]
      exact hHhi_P q hq1 hq2
    refine ⟨(hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hHhi_cast, ?_⟩
    by_cases eq1 : q = 572 - 2 * a
    · subst eq1; simp only [↓reduceIte]
      rw [show dadP tk.elems (572 - 2 * a) = tk.elems + a by unfold dadP; omega]
      exact ((hbm_h1.trans hbm_pq).readVal_nat_unchanged hsbT (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
        rintro j hj (⟨_, _⟩ | ⟨k, _, _, _, _⟩) <;> omega)).trans hrd_dn
    · by_cases eq2 : q = 571 - 2 * a
      · subst eq2; simp only [eq1, ↓reduceIte]
        rw [show dadP tk.elems (571 - 2 * a) = tk.elems + a by unfold dadP; omega]
        exact (((hbm_dn.trans hbm_h1).trans hbm_pq).readVal_nat_unchanged hsbS
          (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
                         rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hrd_dm
      · simp only [eq1, eq2, ↓reduceIte]
        have hne_q_n : Hhi q ≠ Hcur 1 := (hms.disj 1 q (Nat.le_refl _) (by omega) (by omega) hq2).symm
        have hne_q_m : Hhi q ≠ Hmid 1 := by
          intro heq
          obtain ⟨j, hj1, hjl, hj_eq⟩ := (PermOn.mem_iff hp1).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
          by_cases ej1 : j = 1
          · subst ej1; simp only [↓reduceIte] at hj_eq
            exact hms.disj (K - a) q (by omega) (Nat.le_refl _) (by omega) hq2 (hj_eq.trans heq.symm)
          · simp only [ej1, ↓reduceIte] at hj_eq
            exact hms.disj j q (by omega) (by omega) (by omega) hq2 (hj_eq.trans heq.symm)
        have hq_cap : Hhi q < tk.treeCap := by
          rcases (hms.active_iff (Hhi q)).mp (Or.inr ⟨q, by omega, hq2, rfl⟩) with hL | hR <;> omega
        exact (hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans (hdad_P q (by omega) hq2)
  · intro u hu_el hfz
    have hne_un : u ≠ Hcur 1 := by
      intro heq; subst heq
      rcases (hms.active_iff (Hcur 1)).mp (Or.inl ⟨1, Nat.le_refl _, by omega, rfl⟩) with hL | hR
      · exact hL.2 hfz
      · omega
    have hne_um : u ≠ Hmid 1 := by
      intro heq; subst heq
      obtain ⟨j, hj1, hjl, hj_eq⟩ := (PermOn.mem_iff hp1).mp ⟨1, Nat.le_refl _, by omega, rfl⟩
      have hact : (Hmid 1 ≤ maxCode ∧ freq1 (Hmid 1) ≠ 0) ∨ (tk.elems ≤ Hmid 1 ∧ Hmid 1 < tk.elems + a) := by
        by_cases ej1 : j = 1
        · subst ej1; simp only [↓reduceIte] at hj_eq; exact (hms.active_iff _).mp (Or.inl ⟨K - a, by omega, Nat.le_refl _, hj_eq⟩)
        · simp only [ej1, ↓reduceIte] at hj_eq; exact (hms.active_iff _).mp (Or.inl ⟨j, by omega, by omega, hj_eq⟩)
      rcases hact with hL | hR
      · exact hL.2 hfz
      · omega
    exact (hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans (hzero_P u hu_el hfz)
  · intro i hi_cap
    obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hfcdl_P i hi_cap
    have hfc_End : ∃ fc : BitVec 16, Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) := by
      by_cases ei : i = tk.elems + a
      · subst ei; exact ⟨BitVec.ofNat 16 newFreq, (((((hbm_dp.trans hbm_dm).trans hbm_dn).trans hbm_h1).trans hbm_pq).readVal_nat_unchanged hsbQ
          (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
                         rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hrd_fr⟩
      · exact ⟨fc0, (hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hfc0⟩
    have hdl_End : ∃ dl : BitVec 16, Sem.readVal prog.tags mEnd stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) := by
      by_cases ein : i = Hcur 1
      · subst ein; exact ⟨BitVec.ofNat 16 (tk.elems + a), ((hbm_h1.trans hbm_pq).readVal_nat_unchanged hsbT (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
          rintro j hj (⟨_, _⟩ | ⟨k, _, _, _, _⟩) <;> omega)).trans hrd_dn⟩
      · by_cases eim : i = Hmid 1
        · subst eim; exact ⟨BitVec.ofNat 16 (tk.elems + a), (((hbm_dn.trans hbm_h1).trans hbm_pq).readVal_nat_unchanged
            hsbS (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
            rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hrd_dm⟩
        · exact ⟨dl0, (hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hdl0⟩
    obtain ⟨fc1, hfc1⟩ := hfc_End; obtain ⟨dl1, hdl1⟩ := hdl_End
    exact ⟨fc1, dl1, hfc1, hdl1⟩
  · intro i hi573
    by_cases ei : i = tk.elems + a
    · subst ei; exact ⟨BitVec.ofNat 8 newDep, ((((hbm_dm.trans hbm_dn).trans hbm_h1).trans hbm_pq).readVal_nat_unchanged hsbR
        (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
                       rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans (by simpa [Nat.one_mul] using hrd_dp)⟩
    · obtain ⟨dv, hdv⟩ := hdep_all_P i hi573
      exact ⟨dv, (hbm_PE.readVal_nat_unchanged hsbP (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hdv⟩
  · exact mergeHist_step hhist (by omega) (by have := htk_b.2.1; omega) hmc_lt
      (fun i h1 h2 => hms.cur_lt h1 h2) hp1 hp2 hmin_cur
      (fun i h1 h2 => by
        have hr := HeapOK.root_min (smallerNat_ok freqNext depNext) hok_mid_next i h1 h2
        have l1 := hmid_lt_0 1 (Nat.le_refl _) (by omega); have l2 := hmid_lt_0 i h1 h2
        have e1 := hfn_def (Hmid 1); have e2 := hfn_def (Hmid i)
        rw [ite_eq_right (by omega)] at e1 e2
        simp only [smallerNat, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hr
        omega)
      (fun u hu => by rw [hfn_def, ite_eq_right hu])
      (by rw [hfn_def, ite_eq_left rfl, hnew])

/-- Middle statements of Loop 3 body: `Freq`, `depth`, `Dad`, `s->heap[1] = node++` + `buildTree_loop3_finish_vc`. -/
private theorem buildTree_loop3_merge_vc {prog : Prog} {gEnv : Env} {m0 mS0 mP : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {afterBody : SymState → Prop}
    {stBid : BlockId} {sblkP : Block} {tk : TreeKind}
    {K maxCode a : Nat} {freq1 freqCur depCur Hcur Hhi Hmid : Nat → Nat}
    {stVal : Val}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hsbP : mP.blocks stBid = some sblkP) (hsrwP : sblkP.perm = .rw)
    (hsszP : 5968 ≤ sblkP.size) (hsbaP : sblkP.baseAddr.toNat % 8 = 0)
    (ha_lt : a < K - 1)
    (hms : MergeState tk maxCode freq1 K a Hcur Hhi)
    (hp1 : PermOn Hmid (fun i => if i = 1 then Hcur (K - a) else Hcur i) (K - a - 1))
    (hok_mid : HeapOK (smallerNat freqCur depCur) Hmid (K - a - 1) 0)
    (hbm_S0_P : BlkMut mS0 mP stBid (fun off =>
      (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)))
    (hhl_P : Sem.readVal prog.tags mP stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - a - 1))))
    (hhm_P : Sem.readVal prog.tags mP stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * (a + 1)))))
    (hHmid_P : ∀ i, 1 ≤ i → i ≤ K - a - 1 →
      Sem.readVal prog.tags mP stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid i))))
    (hHhi_P : ∀ q, 573 - 2 * (a + 1) ≤ q → q < 573 →
      Sem.readVal prog.tags mP stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits
          (if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q))))
    (hdad_P : ∀ q, 573 - 2 * a ≤ q → q < 573 →
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * Hhi q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_P : ∀ u < tk.elems, freq1 u = 0 →
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq_P : ∀ u < tk.elems + a, freqCur u < 65536 ∧
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freqCur u))))
    (hfreq_eq1 : ∀ u < tk.elems, freqCur u = freq1 u)
    (hdep_P : ∀ u < tk.elems + a, depCur u < 256 ∧
      Sem.readVal prog.tags mP stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (depCur u))))
    (hfcdl_P : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mP stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_all_P : ∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags mP stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hk_after : Loop3StepPost prog mS0 os stBid tk K maxCode a freq1 Hcur Hhi Hmid stVal afterBody)
    (hhist : MergeHist tk.elems maxCode K a freqCur Hcur Hhi)
    (hmin_cur : ∀ i, 1 ≤ i → i ≤ K - a → freqCur (Hcur 1) ≤ freqCur (Hcur i)) :
    match annStmtAt (buildTreeStmts prog) 12 with
    | .doWhileLoop (.block bodyStmts) _ _ _ =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
        { normal := fun s' => afterBody (s'.exitBlock 9 0),
          onBreak := ob, onContinue := fun s' => afterBody (s'.exitBlock 9 0), onReturn := oret, onGoto := og }
        { regs := buildTreeRegs stBid tk stVal
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))),
          stack := [], mem := mP, os := os }
        (bodyStmts.drop 4)
    | _ => True := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hK2 := hms.K2; have hKle := hms.Kle; have hmc_lt := hms.mc_lt
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_u8 : sizeofTy prog.tags (.typedef "uch" (.int .u8)) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  let nIdx := Hcur 1
  let mIdx := Hmid 1
  let ndIdx := tk.elems + a
  have hn_lt : nIdx < ndIdx := hms.cur_lt (Nat.le_refl _) (by omega)
  have ⟨hne_nm_0, hmid_lt_0, _⟩ := mergeState_step hms ha_lt hp1 (PermOn.refl _ (K - a - 1))
  have hm_lt : mIdx < ndIdx := hmid_lt_0 1 (Nat.le_refl _) (by omega)
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop, annStmtAt]
  intro ob oret og
  rw [show Int.add (tk.elems : Int) (a : Int) = ((ndIdx : Nat) : Int) by
    change (tk.elems : Int) + (a : Int) = ↑(tk.elems + a); omega]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let newFreq := (freqCur nIdx + freqCur mIdx) % 65536
  refine vcExprDiscard_ctData_write_eq (baseOff := tk.treeOff) (idx := ndIdx) (foff := 0)
    (v := BitVec.ofNat 16 newFreq) h.prog_tags_eq rfl hsz_ct hsbP hsrwP (by omega) htk_b.2.2.2.1
    (by omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩) ?_ ?_
  · rw [vcExprR_binary_mk]
    refine TreesBuild.vcExprR_ctData_read (baseOff := tk.treeOff) (idx := nIdx) (el := ctDataCTy)
      h.prog_tags_eq rfl hsz_ct hsbP (by omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (hfreq_P nIdx hn_lt).2 ?_
    refine TreesBuild.vcExprR_ctData_read (baseOff := tk.treeOff) (idx := mIdx) (el := ctDataCTy)
      h.prog_tags_eq rfl hsz_ct hsbP (by omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (hfreq_P mIdx hm_lt).2 ?_
    have hfn := (hfreq_P nIdx hn_lt).1; have hfm := (hfreq_P mIdx hm_lt).1
    refine vcBin_i32_arith (a := freqCur nIdx) (b := freqCur mIdx)
      (res := ((freqCur nIdx + freqCur mIdx : Nat) : Int)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
      (u16_valIntNum hfn) (u16_valIntNum hfm) (by omega) (by omega) (by omega) ⟨rfl, rfl, rfl, ?_⟩
    unfold Sem.castVal Sem.ofIntCast; dsimp only [CTy.isVoid, CTy.unqual, CTy.intKind?]
    simp only [Bool.false_eq_true, ↓reduceIte, show IntKind.i32.signed = true from rfl,
      bv32_ti_ofNat (n := freqCur nIdx + freqCur mIdx) (by omega)]
    congr 2; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 16 ↑(freqCur nIdx + freqCur mIdx)).toNat = (BitVec.ofNat 16 newFreq).toNat
    rw [BitVec.ofInt_natCast]; simp only [newFreq, BitVec.toNat_ofNat]; omega
  intro mQ hbm_fr hrd_fr
  dsimp only
  obtain ⟨sblkQ, hsbQ, hmetaQ, _⟩ := hbm_fr.blkRel sblkP hsbP
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let maxDep := if depCur mIdx ≤ depCur nIdx then depCur nIdx else depCur mIdx
  let newDep := (maxDep + 1) % 256
  have hdn_Q : Sem.readVal prog.tags mQ stBid (Int64.ofNat (5308 + nIdx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 (depCur nIdx))) :=
    (hbm_fr.readVal_nat_unchanged hsbP (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdep_P nIdx hn_lt).2
  have hdm_Q : Sem.readVal prog.tags mQ stBid (Int64.ofNat (5308 + mIdx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 (depCur mIdx))) :=
    (hbm_fr.readVal_nat_unchanged hsbP (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdep_P mIdx hm_lt).2
  refine vcExprDiscard_arr_write_int (baseOff := 5308) (elemSz := 1) (idx := ndIdx)
    (el := .typedef "uch" (.int .u8)) (k := .u8) (v := BitVec.ofNat 8 newDep)
    rfl rfl hsz_u8 rfl hsbQ (hmetaQ.permEq.symm.trans hsrwP)
    (by rw [hmetaQ.baseAddrEq]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by rw [hmetaQ.sizeEq]; omega) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsbQ fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩) ?_ ?_
  · rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
    refine vcExprR_arr_elem (baseOff := 5308) (idx := nIdx) (elemSz := 1) (el := .typedef "uch" (.int .u8))
      rfl hsz_u8 (by decide) hsbQ (by rw [hmetaQ.sizeEq]; omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbQ fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by simpa [Nat.one_mul] using hdn_Q) ?_
    refine vcExprR_arr_elem (baseOff := 5308) (idx := mIdx) (elemSz := 1) (el := .typedef "uch" (.int .u8))
      rfl hsz_u8 (by decide) hsbQ (by rw [hmetaQ.sizeEq]; omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbQ fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by simpa [Nat.one_mul] using hdm_Q) ?_
    have hdn_lt := (hdep_P nIdx hn_lt).1; have hdm_lt := (hdep_P mIdx hm_lt).1
    have hmax_lt : maxDep < 256 := by dsimp only [maxDep]; split <;> omega
    refine vcBin_i32_cmp (a := depCur nIdx) (b := depCur mIdx)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl rfl rfl
      (u8_valIntNum hdn_lt) (u8_valIntNum hdm_lt) (by omega) (by omega) ?_
    dsimp only [vcBranch, vcTruthy]
    by_cases hge : depCur mIdx ≤ depCur nIdx
    · rw [cmpOrd_ge_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      refine vcExprR_arr_elem (baseOff := 5308) (idx := nIdx) (elemSz := 1) (el := .typedef "uch" (.int .u8))
        rfl hsz_u8 (by decide) hsbQ (by rw [hmetaQ.sizeEq]; omega) (by omega)
        (vcExprR_arrow_array h.prog_tags_eq rfl hsbQ fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (by simpa [Nat.one_mul] using hdn_Q) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := depCur nIdx) (b := 1) (res := ((maxDep + 1 : Nat) : Int))
        (Or.inl ⟨rfl, by simp [maxDep, hge]⟩) rfl rfl rfl (u8_valIntNum hdn_lt) (by decide)
        (by omega) (by decide) (by omega) ?_
      exact vcCast_int_pure rfl ⟨rfl, rfl, rfl, castVal_uch_of_i32 (by omega)⟩
    · rw [cmpOrd_ge_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      refine vcExprR_arr_elem (baseOff := 5308) (idx := mIdx) (elemSz := 1) (el := .typedef "uch" (.int .u8))
        rfl hsz_u8 (by decide) hsbQ (by rw [hmetaQ.sizeEq]; omega) (by omega)
        (vcExprR_arrow_array h.prog_tags_eq rfl hsbQ fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (by simpa [Nat.one_mul] using hdm_Q) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := depCur mIdx) (b := 1) (res := ((maxDep + 1 : Nat) : Int))
        (Or.inl ⟨rfl, by simp [maxDep, hge]⟩) rfl rfl rfl (u8_valIntNum hdm_lt) (by decide)
        (by omega) (by decide) (by omega) ?_
      exact vcCast_int_pure rfl ⟨rfl, rfl, rfl, castVal_uch_of_i32 (by omega)⟩
  intro mR hbm_dp hrd_dp
  dsimp only
  obtain ⟨sblkR, hsbR, hmetaR, _⟩ := hbm_dp.blkRel sblkQ hsbQ
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_ctData_dad_chain (tOff := tk.treeOff) (nIdx := nIdx) (mIdx := mIdx) (nodeIdx := ndIdx)
    h.prog_tags_eq rfl rfl rfl rfl hsbR (hmetaR.permEq.symm.trans (hmetaQ.permEq.symm.trans hsrwP))
    (by rw [hmetaR.baseAddrEq, hmetaQ.baseAddrEq]; exact hsbaP) htk_b.2.2.2.1
    (by rw [hmetaR.sizeEq, hmetaQ.sizeEq]; omega) (by rw [hmetaR.sizeEq, hmetaQ.sizeEq]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hne_nm_0 ?_
  intro mS mT hbm_dm hrd_dm hbm_dn hrd_dn
  dsimp only
  obtain ⟨sblkT, hsbT, hmetaT, _⟩ := (hbm_dm.trans hbm_dn).blkRel sblkR hsbR
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply vcD_heap1_write_nodePostInc (nodeIdx := ndIdx) h.prog_tags_eq
  · rfl
  · rfl
  · exact hsbT
  · exact hmetaT.permEq.symm.trans (hmetaR.permEq.symm.trans (hmetaQ.permEq.symm.trans hsrwP))
  · rw [hmetaT.sizeEq, hmetaR.sizeEq, hmetaQ.sizeEq]; exact hsszP
  · rw [hmetaT.baseAddrEq, hmetaR.baseAddrEq, hmetaQ.baseAddrEq]; exact hsbaP
  · omega
  intro mU hbm_h1 hrd_h1
  dsimp only
  have hrs_nd : (buildTreeRegs stBid tk stVal
      (.int .i32 (BitVec.ofInt IntKind.i32.bits nIdx))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits mIdx))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ndIdx))).set "node"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ((ndIdx + 1 : Nat) : Int))) (.int .i32) =
    buildTreeRegs stBid tk stVal
      (.int .i32 (BitVec.ofInt IntKind.i32.bits nIdx))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits mIdx))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (a + 1)))) := by
    have h1 : ((ndIdx + 1 : Nat) : Int) = (tk.elems : Int) + ((a : Int) + 1) := by dsimp only [ndIdx]; omega
    rw [h1]; rfl
  rw [hrs_nd]
  obtain ⟨sblkU, hsbU, hmetaU, _⟩ := hbm_h1.blkRel sblkT hsbT
  let freqNext : Nat → Nat := fun u => if u = ndIdx then newFreq else freqCur u
  let depNext : Nat → Nat := fun u => if u = ndIdx then newDep else depCur u
  have hbm_PU := (((hbm_fr.trans hbm_dp).trans hbm_dm).trans hbm_dn).trans hbm_h1
  have hfreq_U : ∀ u < tk.elems + (a + 1), freqNext u < 65536 ∧
      Sem.readVal prog.tags mU stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freqNext u))) := by
    intro u hu
    by_cases eu : u = ndIdx
    · subst eu; simp only [freqNext, ↓reduceIte]
      exact ⟨by dsimp only [newFreq]; omega, ((((hbm_dp.trans hbm_dm).trans hbm_dn).trans hbm_h1).readVal_nat_unchanged hsbQ
        (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
                       rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hrd_fr⟩
    · have hu_lt : u < tk.elems + a := by dsimp only [ndIdx] at eu; omega
      simp only [freqNext, eu, ↓reduceIte]
      exact ⟨(hfreq_P u hu_lt).1, (hbm_PU.readVal_nat_unchanged hsbP (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hfreq_P u hu_lt).2⟩
  have hdep_U : ∀ u < tk.elems + (a + 1), depNext u < 256 ∧
      Sem.readVal prog.tags mU stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (depNext u))) := by
    intro u hu
    by_cases eu : u = ndIdx
    · subst eu; simp only [depNext, ↓reduceIte]
      exact ⟨by dsimp only [newDep]; omega, (((hbm_dm.trans hbm_dn).trans hbm_h1).readVal_nat_unchanged hsbR
        (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
                       rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (by simpa [Nat.one_mul] using hrd_dp)⟩
    · have hu_lt : u < tk.elems + a := by dsimp only [ndIdx] at eu; omega
      simp only [depNext, eu, ↓reduceIte]
      exact ⟨(hdep_P u hu_lt).1, (hbm_PU.readVal_nat_unchanged hsbP (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hdep_P u hu_lt).2⟩
  have hok_mid_next : HeapOK (smallerNat freqNext depNext) Hmid (K - a - 1) 0 := by
    intro c hc2 hcl hcp
    have hp_lt : Hmid (c / 2) < ndIdx := hmid_lt_0 (c / 2) (by omega) (by omega)
    have hc_lt : Hmid c < ndIdx := hmid_lt_0 c (by omega) hcl
    simpa [smallerNat, freqNext, depNext, show Hmid (c / 2) ≠ ndIdx by omega, show Hmid c ≠ ndIdx by omega] using hok_mid c hc2 hcl hcp
  have hfin := buildTree_loop3_finish_vc (afterBody := afterBody) (stVal := stVal)
    h userExt fpq hctr_pq hsbP hsbQ hsbR hsbT hsbU
    (hmetaU.permEq.symm.trans (hmetaT.permEq.symm.trans (hmetaR.permEq.symm.trans (hmetaQ.permEq.symm.trans hsrwP))))
    (by rw [hmetaU.sizeEq, hmetaT.sizeEq, hmetaR.sizeEq, hmetaQ.sizeEq]; exact hsszP)
    (by rw [hmetaU.baseAddrEq, hmetaT.baseAddrEq, hmetaR.baseAddrEq, hmetaQ.baseAddrEq]; exact hsbaP)
    ha_lt hms hp1 hmid_lt_0 hok_mid_next (fun _ => rfl)
    hbm_S0_P hbm_fr hbm_dp hbm_dm hbm_dn hbm_h1 hrd_fr hrd_dp hrd_dm hrd_dn hrd_h1
    hhl_P hhm_P hHmid_P hHhi_P hdad_P hzero_P hfreq_U hfreq_eq1 hdep_U hfcdl_P hdep_all_P hk_after
    hhist hmin_cur rfl
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop, annStmtAt] at hfin
  rw [show Int.add (tk.elems : Int) (Int.add (a : Int) 1) = (tk.elems : Int) + ((a : Int) + 1) from rfl] at hfin
  exact hfin ob oret og

/-- Full Loop 3 body: `pqremove(s, tree, n); m = s->heap[1]; s->heap[--hm] = n; s->heap[--hm] = m;` + `buildTree_loop3_merge_vc`. -/
private theorem buildTree_loop3_pop_vc {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {afterBody : SymState → Prop}
    {stBid : BlockId} {sblkS0 : Block} {tk : TreeKind}
    {K maxCode a : Nat} {freq1 freqCur depCur Hcur Hhi : Nat → Nat}
    {stVal r_n r_m : Val}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (ha_lt : a < K - 1)
    (hms : MergeState tk maxCode freq1 K a Hcur Hhi)
    (hok_cur : HeapOK (smallerNat freqCur depCur) Hcur (K - a) 0)
    (hbm_S0_1 : BlkMut mS0 m1 stBid (fun off =>
      (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)))
    (hhl_1 : Sem.readVal prog.tags m1 stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - a))))
    (hhm_1 : Sem.readVal prog.tags m1 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * a))))
    (hHcur_1 : ∀ i, 1 ≤ i → i ≤ K - a →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur i))))
    (hHhi_1 : ∀ q, 573 - 2 * a ≤ q → q < 573 →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * q)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hhi q))) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * Hhi q + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dadP tk.elems q))))
    (hzero_1 : ∀ u < tk.elems, freq1 u = 0 →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq_1 : ∀ u < tk.elems + a, freqCur u < 65536 ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freqCur u))))
    (hfreq_eq1 : ∀ u < tk.elems, freqCur u = freq1 u)
    (hdep_1 : ∀ u < tk.elems + a, depCur u < 256 ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (depCur u))))
    (hfcdl_1 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_all_1 : ∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hk_cont : ∀ Hmid : Nat → Nat, Loop3StepPost prog mS0 os stBid tk K maxCode a freq1 Hcur Hhi Hmid stVal afterBody)
    (hhist : MergeHist tk.elems maxCode K a freqCur Hcur Hhi) :
    match annStmtAt (buildTreeStmts prog) 12 with
    | .doWhileLoop body _ _ _ =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      vcStmtGen true prog zlibPointerConfig contracts gEnv .void
        { normal := afterBody, onBreak := ob, onContinue := afterBody, onReturn := oret, onGoto := og }
        { regs := buildTreeRegs stBid tk stVal r_n r_m
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))),
          stack := [], mem := m1, os := os }
        body
    | _ => True := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hK2 := hms.K2; have hKle := hms.Kle; have hmc_lt := hms.mc_lt
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm_S0_1.blkRel sblkS0 hsbS0
  have hsrw1 : sblk1.perm = .rw := hmeta1.permEq.symm.trans hsrwS0
  have hssz1 : 5968 ≤ sblk1.size := by rw [hmeta1.sizeEq]; exact hsszS0
  have hsba1 : sblk1.baseAddr.toNat % 8 = 0 := by rw [hmeta1.baseAddrEq]; exact hsbaS0
  have hn_lt : Hcur 1 < tk.elems + a := hms.cur_lt (Nat.le_refl _) (by omega)
  have hlast_lt : Hcur (K - a) < tk.elems + a := hms.cur_lt (by omega) (Nat.le_refl _)
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, annStmtAt]
  intro ob oret og
  rw [show Int.add (tk.elems : Int) (a : Int) = (tk.elems : Int) + (a : Int) from rfl]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))) rfl rfl ⟨_, rfl⟩
    (vcExprR_arr_elem (baseOff := 3008) (idx := 1) (elemSz := 4) (el := .int .i32)
      rfl hsz4 (by decide) hsb1 (by omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
      (hHcur_1 1 (Nat.le_refl _) (by omega))
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩) ?_
  dsimp only
  have hrs_n : (buildTreeRegs stBid tk stVal r_n r_m
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a)))).set "n"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))) (.int .i32) =
    buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))) r_m
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))) := rfl
  rw [hrs_n, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply vcD_heap1_write_popLast (len := K - a) (lastV := Hcur (K - a)) h.prog_tags_eq
  · rfl
  · exact hsb1
  · exact hsrw1
  · exact hssz1
  · exact hsba1
  · omega
  · omega
  · omega
  · dsimp only; rw [show ((K - a : Nat) : Int) = (K : Int) - (a : Int) by omega]; exact hhl_1
  · exact hHcur_1 (K - a) (by omega) (Nat.le_refl _)
  intro mA mB hbm_hl hhl_A hbm_h1 hrd_h1
  dsimp only
  obtain ⟨sblkA_hl, hsbA_hl, _⟩ := hbm_hl.blkRel sblk1 hsb1
  have hbm_1B := hbm_hl.trans hbm_h1
  obtain ⟨sblkB, hsbB, hmetaB, _⟩ := hbm_1B.blkRel sblk1 hsb1
  have hsrwB : sblkB.perm = .rw := hmetaB.permEq.symm.trans hsrw1
  have hsszB : 5968 ≤ sblkB.size := by rw [hmetaB.sizeEq]; exact hssz1
  have hsbaB : sblkB.baseAddr.toNat % 8 = 0 := by rw [hmetaB.baseAddrEq]; exact hsba1
  let Hpop1 : Nat → Nat := fun i => if i = 1 then Hcur (K - a) else Hcur i
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcD_call_pqdownheap (k0 := 1) (heapLen := K - a - 1) (treeN := tk.elems + a)
    (H0 := Hpop1) (freq := freqCur) (dep := depCur)
    h userExt fpq hctr_pq rfl rfl rfl rfl hsbB hsrwB hsszB hsbaB (by omega) (by omega) (by omega) (by omega)
    ((hbm_h1.readVal_nat_unchanged (off := 5300) hsbA_hl
      (by omega) (by rw [hsz4]; intro j hj; omega)).trans hhl_A)
    (fun i hi1 hi2 => by
      by_cases ei : i = 1
      · subst ei; simp only [Hpop1, ↓reduceIte]; exact ⟨hlast_lt, hrd_h1⟩
      · simp only [Hpop1, ei, ↓reduceIte]
        exact ⟨hms.cur_lt hi1 (by omega), (hbm_1B.readVal_nat_unchanged hsb1 (by omega) (by
          rw [hsz4]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hHcur_1 i hi1 (by omega))⟩)
    (fun u hu => ⟨(hfreq_1 u hu).1, (hbm_1B.readVal_nat_unchanged hsb1 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hfreq_1 u hu).2⟩)
    (fun u hu => ⟨(hdep_1 u hu).1, (hbm_1B.readVal_nat_unchanged hsb1 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hdep_1 u hu).2⟩)
    (heapOK_replace_root hok_cur (by omega) (fun i hi2 _ => by simp [Hpop1, show i ≠ 1 by omega]))
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
  intro mC Hmid hbm_pq1 hp1 hok_mid hHmid_C
  simp only [SymState.exitBlock,
    show ∀ a b c d e f g, (buildTreeRegs a b c d e f g).length = 9 from fun _ _ _ _ _ _ _ => rfl,
    List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  obtain ⟨sblkC, hsbC, hmetaC, _⟩ := hbm_pq1.blkRel sblkB hsbB
  have hsrwC : sblkC.perm = .rw := hmetaC.permEq.symm.trans hsrwB
  have hsszC : 5968 ≤ sblkC.size := by rw [hmetaC.sizeEq]; exact hsszB
  have hsbaC : sblkC.baseAddr.toNat % 8 = 0 := by rw [hmetaC.baseAddrEq]; exact hsbaB
  have hm_lt : Hmid 1 < tk.elems + a := (hHmid_C 1 (Nat.le_refl _) (by omega)).1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1))) rfl rfl ⟨_, rfl⟩
    (vcExprR_arr_elem (baseOff := 3008) (idx := 1) (elemSz := 4) (el := .int .i32)
      rfl hsz4 (by decide) hsbC (by omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
      (hHmid_C 1 (Nat.le_refl _) (by omega)).2
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩) ?_
  dsimp only
  have hrs_m : (buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1))) r_m
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a)))).set "m"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1))) (.int .i32) =
    buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + a))) := rfl
  rw [hrs_m]
  have hbm_1C := hbm_1B.trans hbm_pq1
  have hhm_C : Sem.readVal prog.tags mC stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * a))) :=
    (hbm_1C.readVal_nat_unchanged (off := 5304) hsb1 (by omega) (by
      rw [hsz4]; rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) <;> omega)).trans hhm_1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply vcD_heap_preDec_write (hm := 573 - 2 * a) (valN := Hcur 1) h.prog_tags_eq
  · rfl
  · exact hsbC
  · exact hsrwC
  · exact hsszC
  · exact hsbaC
  · omega
  · omega
  · omega
  · dsimp only; rw [show ((573 - 2 * a : Nat) : Int) = 573 - 2 * (a : Int) by omega]; exact hhm_C
  · intro _ _ _ _
    dsimp only
    rw [vcExprR_var_mk, show (buildTreeRegs _ _ _ _ _ _ _).lookup "n" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)), .int .i32) from rfl, vcVarCont_some]
    exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl⟩
  intro mD1 mD hbm_hm1 hhm_D1 hbm_hn hrd_hn
  dsimp only
  obtain ⟨sblkD1, hsbD1, _⟩ := hbm_hm1.blkRel sblkC hsbC
  obtain ⟨sblkD, hsbD, hmetaD, _⟩ := (hbm_hm1.trans hbm_hn).blkRel sblkC hsbC
  have hsrwD : sblkD.perm = .rw := hmetaD.permEq.symm.trans hsrwC
  have hsszD : 5968 ≤ sblkD.size := by rw [hmetaD.sizeEq]; exact hsszC
  have hsbaD : sblkD.baseAddr.toNat % 8 = 0 := by rw [hmetaD.baseAddrEq]; exact hsbaC
  have hhm_D : Sem.readVal prog.tags mD stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((572 - 2 * a : Nat) : Int))) := by
    have h0 := (hbm_hn.readVal_nat_unchanged (off := 5304) hsbD1
      (by omega) (by rw [hsz4]; intro j hj; omega)).trans hhm_D1
    rwa [show 573 - 2 * a - 1 = 572 - 2 * a by omega] at h0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  apply vcD_heap_preDec_write (hm := 572 - 2 * a) (valN := Hmid 1) h.prog_tags_eq
  · rfl
  · exact hsbD
  · exact hsrwD
  · exact hsszD
  · exact hsbaD
  · omega
  · omega
  · omega
  · exact hhm_D
  · intro _ _ _ _
    dsimp only
    rw [vcExprR_var_mk, show (buildTreeRegs _ _ _ _ _ _ _).lookup "m" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)), .int .i32) from rfl, vcVarCont_some]
    exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl⟩
  intro mP1 mP hbm_hm2 hhm_P1 hbm_hm hrd_hm
  dsimp only
  obtain ⟨sblkP1, hsbP1, _⟩ := hbm_hm2.blkRel sblkD hsbD
  obtain ⟨sblkP, hsbP, hmetaP, _⟩ := (hbm_hm2.trans hbm_hm).blkRel sblkD hsbD
  have hbm_CP := ((hbm_hm1.trans hbm_hn).trans hbm_hm2).trans hbm_hm
  have hbm_1P : BlkMut m1 mP stBid (fun off => 3008 ≤ off ∧ off < 5308) :=
    (hbm_1C.trans hbm_CP).mono (fun _ hi => by
      rcases hi with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)
  have hbm_S0_P : BlkMut mS0 mP stBid (fun off =>
      (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (3008 ≤ off ∧ off < 5881)) :=
    (hbm_S0_1.trans hbm_1P).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact Or.inr ⟨by omega, by omega⟩)
  have hhm_P : Sem.readVal prog.tags mP stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (573 - 2 * (a + 1)))) := by
    have h0 := (hbm_hm.readVal_nat_unchanged (off := 5304) hsbP1
      (by omega) (by rw [hsz4]; intro j hj; omega)).trans hhm_P1
    rwa [show ((572 - 2 * a - 1 : Nat) : Int) = 573 - 2 * ((a : Int) + 1) by omega] at h0
  have hhl_P : Sem.readVal prog.tags mP stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (K - a - 1))) := by
    have h0 := (((hbm_h1.trans hbm_pq1).trans hbm_CP).readVal_nat_unchanged (off := 5300)
      hsbA_hl (by omega) (by
      rw [hsz4]; rintro j hj ((⟨_, _⟩ | ⟨k, _, _, _, _⟩) | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)) <;> omega)).trans hhl_A
    rwa [show ((K - a - 1 : Nat) : Int) = (K : Int) - (a : Int) - 1 by omega] at h0
  have hmerge := buildTree_loop3_merge_vc (afterBody := afterBody) (stVal := stVal)
    h userExt fpq hctr_pq hsbP (hmetaP.permEq.symm.trans hsrwD)
    (by rw [hmetaP.sizeEq]; exact hsszD) (by rw [hmetaP.baseAddrEq]; exact hsbaD)
    ha_lt hms hp1 hok_mid hbm_S0_P hhl_P hhm_P
    (fun i hi1 hi2 => (hbm_CP.readVal_nat_unchanged hsbC (by omega) (by
      rw [hsz4]; rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hHmid_C i hi1 hi2).2)
    (fun q hq1 hq2 => by
      by_cases eq1 : q = 572 - 2 * a
      · subst eq1; simp only [↓reduceIte]
        exact ((hbm_hm2.trans hbm_hm).readVal_nat_unchanged hsbD (by omega) (by
          rw [hsz4]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (by simpa [show 573 - 2 * a - 1 = 572 - 2 * a by omega] using hrd_hn)
      · by_cases eq2 : q = 571 - 2 * a
        · subst eq2; simp only [eq1, ↓reduceIte]; simpa [show 572 - 2 * a - 1 = 571 - 2 * a by omega] using hrd_hm
        · simp only [eq1, eq2, ↓reduceIte]
          exact ((hbm_1C.trans hbm_CP).readVal_nat_unchanged hsb1 (by omega) (by
            rw [hsz4]; rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨k, _, _, _, _⟩) | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)) <;> omega)).trans
            (hHhi_1 q (by omega) hq2).1)
    (fun q hq1 hq2 => by
      have hq_cap : Hhi q < tk.treeCap := by rcases (hms.active_iff (Hhi q)).mp (Or.inr ⟨q, hq1, hq2, rfl⟩) with hL | hR <;> omega
      exact (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hHhi_1 q hq1 hq2).2)
    (fun u hu hfz => (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hzero_1 u hu hfz))
    (fun u hu => ⟨(hfreq_1 u hu).1, (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfreq_1 u hu).2⟩)
    hfreq_eq1
    (fun u hu => ⟨(hdep_1 u hu).1, (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdep_1 u hu).2⟩)
    (fun i hi => by
      obtain ⟨fc, dl, hfc, hdl⟩ := hfcdl_1 i hi
      exact ⟨fc, dl,
        (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hfc,
        (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdl⟩)
    (fun i hi => by
      obtain ⟨dv, hdv⟩ := hdep_all_1 i hi
      exact ⟨dv, (hbm_1P.readVal_nat_unchanged hsb1 (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdv⟩)
    (hk_cont Hmid) hhist (fun i h1 h2 => by
      have hr := HeapOK.root_min (smallerNat_ok freqCur depCur) hok_cur i h1 h2
      simp only [smallerNat, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hr
      omega)
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop, annStmtAt] at hmerge
  rw [show Int.add (tk.elems : Int) (a : Int) = (tk.elems : Int) + (a : Int) from rfl] at hmerge
  have hm_app := hmerge (fun s' => ob (s'.exitBlock 9 0)) oret (fun lbl s' => og lbl (s'.exitBlock 9 0))
  dsimp only [SymState.exitBlock] at hm_app
  exact hm_app

/-! ## 3. `node = elems;` + Loop 3 + Post-Loop-3 Tail -/

private theorem buildTree_loop3_vc {prog : Prog} {gEnv : Env} {m0 m mL2 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblk sblkL2 : Block} {tk : TreeKind}
    {K maxCode : Nat} {freq0 freq1 dep1 H1 H2 : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal r_nd0 : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (fgb : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_bitlen (GenBitlenPre prog) (GenBitlenPost prog))
    (fgc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hctr_gb : contracts "gen_bitlen" = some fgb.spec.toCallContract)
    (hctr_gc : contracts "gen_codes" = some fgc.spec.toCallContract)
    (hsb0 : m.blocks stBid = some sblk) (hsrw0 : sblk.perm = .rw)
    (hsbL2 : mL2.blocks stBid = some sblkL2) (hsrwL2 : sblkL2.perm = .rw)
    (hsszL2 : 5968 ≤ sblkL2.size) (hsbaL2 : sblkL2.baseAddr.toNat % 8 = 0)
    (htd0 : TreeDescMemOk prog m stBid tk)
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hK2 : 2 ≤ K) (hKle : K ≤ tk.elems) (hmc1 : 1 ≤ maxCode) (hmc_lt : maxCode < tk.elems)
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ K → 1 ≤ i' → i' ≤ K → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ K ∧ H1 i = u) ↔ (u ≤ maxCode ∧ freq1 u ≠ 0))
    (hperm_H1 : PermOn H2 H1 K)
    (hok_H2 : HeapOK (smallerNat freq1 dep1) H2 K 0)
    (hfreq1_def : ∀ i < tk.elems, freq1 i = if D i then 1 else freq0 i)
    (hD_prop : ∀ i < tk.elems, D i = true → i ≤ maxCode ∧ i < 3 ∧ freq0 i = 0)
    (hhi_zero : ∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ D i = false)
    (hdummy_K2 : (∃ i < tk.elems, D i = true) → K = 2)
    (hbm0_L2 : BlkMut m mL2 stBid (BuildTreeModByte tk))
    (hmc_L2 : Sem.readVal prog.tags mL2 stBid (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)))
    (hhl_L2 : Sem.readVal prog.tags mL2 stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits K)))
    (hhm_L2 : Sem.readVal prog.tags mL2 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH2_L2 : ∀ i, 1 ≤ i → i ≤ K → H2 i < tk.elems ∧
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H2 i))))
    (hzero_L2 : ∀ u < tk.elems, freq1 u = 0 →
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq1_L2 : ∀ u < tk.elems, freq1 u < 65536 ∧
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (tk.treeOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq1 u))))
    (hdep1_L2 : ∀ u < tk.elems, dep1 u < 256 ∧
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (dep1 u))))
    (hfcdl_L2 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_L2 : ∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags mL2 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hopt_L2 : Sem.readVal prog.tags mL2 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems)))
    (hstat_L2 : Sem.readVal prog.tags mL2 stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64))) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
      { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := buildTreeRegs stBid tk stVal (.int .i32 0) .undef
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) r_nd0,
        stack := [], mem := mL2, os := os }
      ((buildTreeStmts prog).drop 11) := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) rfl rfl ⟨_, rfl⟩
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩) ?_
  dsimp only
  have hrs_nd0 : (buildTreeRegs stBid tk stVal (.int .i32 0) .undef
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) r_nd0).set "node"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) (.int .i32) =
    buildTreeRegs stBid tk stVal (.int .i32 0) .undef
      (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) := rfl
  rw [hrs_nd0, vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  dsimp only
  constructor
  · refine ⟨stBid, sblkL2, tk, K, maxCode, 0, freq1, freq1, dep1, H2, fun _ => 0, stVal, .int .i32 0, .undef,
      rfl, rfl, rfl, hK2, hKle, hmc1, hmc_lt, by omega,
      by change (match Sem.readVal prog.tags mL2 stBid 5300 (.int .i32) with
           | some (.int .i32 bvl) => bvl.toInt.toNat - 1 | _ => 0) = K - 1 - 0
         rw [hhl_L2]; dsimp only; rw [bv32_toNat_ofInt (by omega)]; rfl,
      rfl, by simp, hsbL2, hsrwL2, hsszL2, hsbaL2, hhl_L2, hfreq1_L2,
      mergeState_init hK2 hKle hmc_lt hH1_inj hH1_iff hperm_H1,
      by simpa [Nat.sub_zero] using hok_H2,
      (BlkMut.refl mL2 stBid).mono (fun _ hc => False.elim hc),
      by simpa using hhl_L2, by simpa using hhm_L2,
      fun i hi1 hi2 => (hH2_L2 i hi1 (by omega)).2,
      fun q hq1 hq2 => by omega,
      hzero_L2, fun u hu => hfreq1_L2 u (by omega), fun _ _ => rfl,
      fun u hu => hdep1_L2 u (by omega), hfcdl_L2, hdep_L2,
      mergeHist_init hH1_inj hH1_iff hperm_H1⟩
  · intro meas3 s1_3 hinv3
    rcases hinv3 with ⟨stBid3, sblk3, tk3, K3, mc3, a, freq1_3, freqCur, depCur, Hcur, Hhi, stVal3, r_n3, r_m3,
      hstk3, _, hos3, hK2_3, hKle_3, hmc1_3, hmc_lt_3, ha_lt, hmeas3, hr0_3, hr1_3,
      hsb3, hsrw3, hssz3, hsba3, hhl0_3, hfreq1_3_rd, hms, hok_cur, hbm_3,
      hhl_3, hhm_3, hHcur_3, hHhi_3, hzero_3, hfreq_3, hfreq_eq1_3, hdep_3, hfcdl_3, hdep_all_3, hhist3⟩
    have ⟨hst_eq, htk_eq, hsv_eq, _, _, hmc_bv_eq, _⟩ := buildTreeRegs_inj hr0_3.symm
    subst stBid3 tk3 stVal3
    have hmc_eq : mc3 = maxCode := by
      injection hmc_bv_eq with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst mc3
    have hK3_eq : K3 = K := by
      have heq := hhl0_3.symm.trans hhl_L2; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst K3
    rw [hsbL2, Option.some.injEq] at hsb3; subst sblk3
    have hfr13_eq : ∀ u < tk.elems, freq1_3 u = freq1 u := by
      intro u hu
      have heq := (hfreq1_3_rd u hu).2.symm.trans (hfreq1_L2 u hu).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hfreq1_3_rd u hu).1, Nat.mod_eq_of_lt (hfreq1_L2 u hu).1] at htn; exact htn
    rcases s1_3 with ⟨r1_3, stk1_3, m1_3, os1_3⟩
    dsimp only at hstk3 hos3 hr1_3 hbm_3 hhl_3 hhm_3 hHcur_3 hHhi_3 hzero_3 hfreq_3 hdep_3 hfcdl_3 hdep_all_3
    subst stk1_3; subst os1_3; subst r1_3
    have hpop := buildTree_loop3_pop_vc (stVal := stVal) (r_n := r_n3) (r_m := r_m3)
      h userExt fpq hctr_pq hsbL2 hsrwL2 hsszL2 hsbaL2 ha_lt hms hok_cur hbm_3
      hhl_3 hhm_3 hHcur_3 hHhi_3 hzero_3 hfreq_3 hfreq_eq1_3 hdep_3 hfcdl_3 hdep_all_3
      (afterBody := fun s2 =>
        vcExprR prog zlibPointerConfig contracts gEnv s2 [] []
          (.binary .ge (.arrow (.var "s") "heap_len") (.lit 2 .i32 .none .dec none)) fun vc _ s3 _ _ =>
          vcBranch vc
            ((btLoop3Ann prog).meas s3 < meas3 ∧
              (btLoop3Ann prog).inv
                { regs := buildTreeRegs stBid tk stVal (.int .i32 0) .undef
                    (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
                    (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)),
                  stack := [], mem := mL2, os := os }
                ((btLoop3Ann prog).meas s3) s3)
            (vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
              { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
                  (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
                onBreak := fun _ => False, onContinue := fun _ => False,
                onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
              s3 ((buildTreeStmts prog).drop 13)))
      (fun Hmid mEnd Hnext freqNext depNext hms_n hok_n hbm_n hhl_n hhm_n hHnext_n hHhi_n hzero_n hfreq_n hfeq1_n hdep_n hfcdl_n hdep_all_n hhist_n => by
        obtain ⟨sblkE, hsbE, hmetaE, _⟩ := hbm_n.blkRel sblkL2 hsbL2
        have hsrwE : sblkE.perm = .rw := hmetaE.permEq.symm.trans hsrwL2
        have hsszE : 5968 ≤ sblkE.size := by rw [hmetaE.sizeEq]; exact hsszL2
        have hsbaE : sblkE.baseAddr.toNat % 8 = 0 := by rw [hmetaE.baseAddrEq]; exact hsbaL2
        rw [vcExprR_binary_mk]
        refine vcExprR_stField_read h.prog_tags_eq rfl hsbE fd_heap_len (fun _ _ hc => by cases hc) (by decide) hhl_n ?_
        rw [vcExprR_lit_mk]
        refine vcBin_i32_cmp (a := K - (a + 1)) (b := 2)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl rfl rfl
          (by rw [show (K : Int) - ((a : Int) + 1) = ↑(K - (a + 1)) by omega]; exact bv32_valIntNum (by omega) (by omega))
          (by decide) (by omega) (by decide) ?_
        by_cases hge2 : 2 ≤ K - (a + 1)
        · rw [cmpOrd_ge_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          have hsub_eq : K - (a + 1) - 1 = K - 1 - (a + 1) := by omega
          have hmeas_eq : (btLoop3Ann prog).meas
              { regs := buildTreeRegs stBid tk stVal
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1)))
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode))
                  (.int .i32 (BitVec.ofInt IntKind.i32.bits (tk.elems + (a + 1)))),
                stack := [], mem := mEnd, os := os } = K - 1 - (a + 1) := by
            change (match Sem.readVal prog.tags mEnd stBid 5300 (.int .i32) with
              | some (.int .i32 bvl) => bvl.toInt.toNat - 1 | _ => 0) = K - 1 - (a + 1)
            rw [hhl_n]; dsimp only
            rw [show (K : Int) - ((a : Int) + 1) = ↑(K - (a + 1)) by omega, bv32_toNat_ofInt (by omega)]
            exact hsub_eq
          exact ⟨by rw [hmeas_eq, hmeas3]; omega,
            stBid, sblkL2, tk, K, maxCode, a + 1, freq1_3, freqNext, depNext, Hnext,
            fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q,
            stVal, _, _, rfl, rfl, rfl, hK2, hKle, hmc1, hmc_lt, by omega, hmeas_eq,
            rfl, rfl, hsbL2, hsrwL2, hsszL2, hsbaL2, hhl_L2, hfreq1_3_rd, hms_n, hok_n, hbm_n,
            hhl_n, hhm_n, hHnext_n, hHhi_n, hzero_n, hfreq_n, hfeq1_n, hdep_n, hfcdl_n, hdep_all_n, hhist_n⟩
        · rw [cmpOrd_ge_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          have ha_end : a + 1 = K - 1 := by omega
          have hrem1 : K - (a + 1) = 1 := by omega
          have hms_f1 : MergeState tk maxCode freq1 K (K - 1) Hnext
              (fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q) := by
            have h0 : MergeState tk maxCode freq1_3 K (K - 1) Hnext _ := ha_end ▸ hms_n
            exact ⟨h0.K2, h0.Kle, h0.mc_lt, h0.a_le, h0.cur_inj, h0.hi_inj, h0.disj,
              fun u => (h0.active_iff u).trans (or_congr_left ⟨fun ⟨hu, hnz⟩ => ⟨hu, hfr13_eq u (by omega) ▸ hnz⟩,
                fun ⟨hu, hnz⟩ => ⟨hu, (hfr13_eq u (by omega)).symm ▸ hnz⟩⟩),
              h0.hi_bound, h0.root_at_end⟩
          have hbm0_E : BlkMut m mEnd stBid (BuildTreeModByte tk) :=
            (hbm0_L2.trans hbm_n).mono (fun _ hi => by
              rcases hi with h0 | (h1 | h2)
              · exact h0
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          have htail := buildTree_after_loop3_vc (os := os) (stVal := stVal)
            (r_n := .int .i32 (BitVec.ofInt IntKind.i32.bits (Hcur 1)))
            (r_m := .int .i32 (BitVec.ofInt IntKind.i32.bits (Hmid 1))) (r0Len := r0Len)
            h userExt fgb fgc hctr_gb hctr_gc hsb0 hsrw0 hsbE hsrwE hsszE hsbaE
            htd0 hopt0 hstat0 hfreq0 hmc1 hms_f1 hfreq1_def hD_prop hhi_zero hdummy_K2 hbm0_E
            ((hbm_n.readVal_nat_unchanged hsbL2 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hmc_L2)
            (by rw [show (1 : Int) = (K : Int) - ((a : Int) + 1) by omega]; exact hhl_n)
            (by rw [show (573 : Int) - 2 * ((K : Int) - 1) = 573 - 2 * ((a : Int) + 1) by omega]; exact hhm_n)
            (hHnext_n 1 (Nat.le_refl _) (by omega))
            (fun q hq1 hq2 => hHhi_n q (by omega) hq2)
            (fun u hu hfz => hzero_n u hu ((hfr13_eq u hu).trans hfz))
            (fun i hi => by
              have hfn := hfreq_n i (by omega)
              have heq_f : freqNext i = freq1 i := (hfeq1_n i (by omega)).trans (hfr13_eq i (by omega))
              exact ⟨heq_f ▸ hfn.1, heq_f ▸ hfn.2⟩)
            hfcdl_n hdep_all_n
            ((hbm_n.readVal_nat_unchanged (off := 5912) hsbL2 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hopt_L2)
            ((hbm_n.readVal_nat_unchanged (off := 5920) hsbL2 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hstat_L2)
            (show MergeHist tk.elems maxCode K (K - 1) freqNext Hnext _ from ha_end ▸ hhist_n)
            (fun u hu => (hfeq1_n u hu).trans (hfr13_eq u hu))
          rw [show (tk.elems : Int) + ((K : Int) - 1) = (tk.elems : Int) + ((a : Int) + 1) by omega] at htail
          exact htail) hhist3
    dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
      List.any, List.contains, List.elem, Bool.or, List.drop, annStmtAt] at hpop
    rw [show Int.add (tk.elems : Int) (a : Int) = (tk.elems : Int) + (a : Int) from rfl] at hpop
    exact hpop _ _ _

/-! ## 4. `desc->max_code = max_code;` + Loop 2 + Loop 3 -/

theorem buildTree_loop2_vc {prog : Prog} {gEnv : Env} {m0 m mL1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblk sblkL1 : Block} {tk : TreeKind}
    {K maxCode : Nat} {freq0 freq1 H1 : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal r_nd0 : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (fgb : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_bitlen (GenBitlenPre prog) (GenBitlenPost prog))
    (fgc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hctr_gb : contracts "gen_bitlen" = some fgb.spec.toCallContract)
    (hctr_gc : contracts "gen_codes" = some fgc.spec.toCallContract)
    (hsb0 : m.blocks stBid = some sblk) (hsrw0 : sblk.perm = .rw)
    (hsbL1 : mL1.blocks stBid = some sblkL1) (hsrwL1 : sblkL1.perm = .rw)
    (hsszL1 : 5968 ≤ sblkL1.size) (hsbaL1 : sblkL1.baseAddr.toNat % 8 = 0)
    (htd0 : TreeDescMemOk prog m stBid tk)
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hK2 : 2 ≤ K) (hKle : K ≤ tk.elems) (hmc1 : 1 ≤ maxCode) (hmc_lt : maxCode < tk.elems)
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ K → 1 ≤ i' → i' ≤ K → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ K ∧ H1 i = u) ↔ (u ≤ maxCode ∧ freq1 u ≠ 0))
    (hfreq1_def : ∀ i < tk.elems, freq1 i = if D i then 1 else freq0 i)
    (hD_prop : ∀ i < tk.elems, D i = true → i ≤ maxCode ∧ i < 3 ∧ freq0 i = 0)
    (hhi_zero : ∀ i, maxCode < i → i < tk.elems → freq0 i = 0 ∧ D i = false)
    (hdummy_K2 : (∃ i < tk.elems, D i = true) → K = 2)
    (hbm0_L1 : BlkMut m mL1 stBid (BuildTreeModByte tk))
    (hhl_L1 : Sem.readVal prog.tags mL1 stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits K)))
    (hhm_L1 : Sem.readVal prog.tags mL1 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH1_rd : ∀ i, 1 ≤ i → i ≤ K → Sem.readVal prog.tags mL1 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i))))
    (hzero_L1 : ∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags mL1 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfreq1_rd : ∀ i < tk.elems, freq1 i < 65536 ∧ Sem.readVal prog.tags mL1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq1 i))))
    (hfcdl_L1 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mL1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mL1 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_L1 : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags mL1 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hopt_L1 : Sem.readVal prog.tags mL1 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems)))
    (hstat_L1 : Sem.readVal prog.tags mL1 stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64))) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
      { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) r_nd0,
        stack := [], mem := mL1, os := os }
      ((buildTreeStmts prog).drop 9) := by
  have htk_b := tk.bounds
  have hdesc_ge : 2904 ≤ tk.descOff := by cases tk <;> decide
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_treeDesc_write_maxCode (dBid := stBid) (dOff := tk.descOff)
    (v := BitVec.ofInt IntKind.i32.bits maxCode) h.prog_tags_eq rfl hsbL1 hsrwL1 hsbaL1
    htk_b.2.2.2.2.2.1 (by omega) (by omega)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩) ?_
  intro mMC hbm_mc hmc_MC
  dsimp only
  obtain ⟨sblkMC, hsbMC, hmetaMC, _⟩ := hbm_mc.blkRel sblkL1 hsbL1
  have hsrwMC : sblkMC.perm = .rw := hmetaMC.permEq.symm.trans hsrwL1
  have hsszMC : 5968 ≤ sblkMC.size := by rw [hmetaMC.sizeEq]; exact hsszL1
  have hsbaMC : sblkMC.baseAddr.toNat % 8 = 0 := by rw [hmetaMC.baseAddrEq]; exact hsbaL1
  have hhl_MC : Sem.readVal prog.tags mMC stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits K)) :=
    (hbm_mc.readVal_nat_unchanged (off := 5300) hsbL1 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhl_L1
  let dep1 : Nat → Nat := fun u =>
    match Sem.readVal prog.tags mMC stBid (Int64.ofNat (5308 + u)) (.int .u8) with
    | some (.int .u8 bv) => bv.toNat
    | _ => 0
  have hdep1_MC : ∀ u < tk.elems, dep1 u < 256 ∧
      Sem.readVal prog.tags mMC stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (dep1 u))) := by
    intro u hu
    obtain ⟨dv, hdv⟩ := hdep_L1 u (by omega)
    have hdv_MC : Sem.readVal prog.tags mMC stBid (Int64.ofNat (5308 + u)) (.int .u8) = some (.int .u8 dv) :=
      (hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
        (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdv
    have hdu : dep1 u = dv.toNat := by dsimp only [dep1]; rw [hdv_MC]; rfl
    rw [hdu]; exact ⟨dv.isLt, by simpa using hdv_MC⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_forLoop_mk]
  dsimp only
  constructor
  · refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits ((K / 2 : Nat) : Int))) rfl rfl ⟨_, rfl⟩ ?_ ?_
    · rw [vcExprR_binary_mk]
      refine vcExprR_stField_read h.prog_tags_eq rfl hsbMC fd_heap_len (fun _ _ hc => by cases hc) (by decide) hhl_MC ?_
      rw [vcExprR_lit_mk]
      exact vcBin_i32_div2 rfl rfl (by omega) ⟨rfl, rfl, rfl, vcCast_int_pure rfl (bv32_cast_eq (by omega) (by omega))⟩
    · dsimp only
      refine ⟨stBid, sblkMC, tk, K, maxCode, K / 2, H1, H1, freq1, dep1, stVal, r_nd0,
        rfl, rfl, rfl, hK2, hKle, hmc1, hmc_lt, Nat.le_refl _,
        by rw [show (btLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((K / 2 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
        rfl, rfl, hsbMC, hsrwMC, hsszMC, hsbaMC, hhl_MC,
        fun i hi1 hi2 => ⟨by have := ((hH1_iff (H1 i)).mp ⟨i, hi1, hi2, rfl⟩).1; omega,
          (hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
            (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hH1_rd i hi1 hi2)⟩,
        fun u hu => ⟨(hfreq1_rd u hu).1, (hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfreq1_rd u hu).2⟩,
        hdep1_MC, (BlkMut.refl mMC stBid).mono (fun _ hc => False.elim hc),
        PermOn.refl H1 K, fun c hc2 hcl hcp => by omega,
        fun i hi1 hi2 => ⟨by have := ((hH1_iff (H1 i)).mp ⟨i, hi1, hi2, rfl⟩).1; omega,
          (hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
            (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hH1_rd i hi1 hi2)⟩⟩
  · intro meas2 sL2 hinv2
    rcases hinv2 with ⟨stBid', sblkMC', tk', K', mc', n2, H1', H2, freq1', dep1', stVal', r_nd0',
      hstk1, _, hos2, hK2', hKle', hmc1', hmc_lt', hn2_le, hmeas2, hr0_2, hr1_2,
      hsbMC', hsrwMC', hsszMC', hsbaMC', hhl_MC', hH1_MC', hfr_MC', hdp_MC',
      hbm_L2, hperm_L2, hok_L2, hH2_rd⟩
    have ⟨hst_eq, htk_eq, hsv_eq, _, _, hmc_bv_eq, hnd_eq⟩ := buildTreeRegs_inj hr0_2.symm
    subst stBid' tk' stVal' r_nd0'
    have hmc_eq : mc' = maxCode := by
      injection hmc_bv_eq with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst mc'
    have hK_eq : K' = K := by
      have heq := hhl_MC'.symm.trans hhl_MC; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst K'
    rw [hsbMC, Option.some.injEq] at hsbMC'; subst sblkMC'
    rcases sL2 with ⟨rL2, stkL2, mL2, osL2⟩
    dsimp only at hstk1 hos2 hr1_2 hbm_L2 hH2_rd
    subst stkL2; subst osL2; subst rL2
    obtain ⟨sblkL2, hsbL2, hmetaL2, _⟩ := hbm_L2.blkRel sblkMC hsbMC
    have hsrwL2 : sblkL2.perm = .rw := hmetaL2.permEq.symm.trans hsrwMC
    have hsszL2 : 5968 ≤ sblkL2.size := by rw [hmetaL2.sizeEq]; exact hsszMC
    have hsbaL2 : sblkL2.baseAddr.toNat % 8 = 0 := by rw [hmetaL2.baseAddrEq]; exact hsbaMC
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := n2) (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hn_ge1 : 1 ≤ n2
    · rw [cmpOrd_ge_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_expr_mk]
      refine vcD_call_pqdownheap (k0 := n2) (heapLen := K) (treeN := tk.elems)
        (H0 := H2) (freq := freq1') (dep := dep1')
        h userExt fpq hctr_pq rfl rfl rfl rfl hsbL2 hsrwL2 hsszL2 hsbaL2 (by omega)
        hn_ge1 (by omega) (by omega)
        ((hbm_L2.readVal_nat_unchanged (off := 5300) hsbMC (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhl_MC')
        hH2_rd
        (fun u hu => ⟨(hfr_MC' u hu).1, (hbm_L2.readVal_nat_unchanged hsbMC (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfr_MC' u hu).2⟩)
        (fun u hu => ⟨(hdp_MC' u hu).1, (hbm_L2.readVal_nat_unchanged hsbMC (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdp_MC' u hu).2⟩)
        hok_L2 (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
      intro mL2' H2' hbm_pq hperm' hok' hH2'_rd
      dsimp only
      refine vcD_var_incDec_i32 (op := .postDec) (a := n2) (a' := ((n2 - 1 : Nat) : Int))
        rfl (by dsimp only; omega) (by omega) (by omega) ?_
      dsimp only
      refine ⟨by rw [hmeas2, show (btLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((n2 - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)]; omega,
        stBid, sblkMC, tk, K, maxCode, n2 - 1, H1', H2', freq1', dep1', stVal, r_nd0,
        rfl, rfl, rfl, hK2, hKle, hmc1, hmc_lt, by omega,
        by rw [show (btLoop2Ann prog).meas _ = (BitVec.ofInt IntKind.i32.bits ((n2 - 1 : Nat) : Int)).toInt.toNat from rfl, bv32_toNat_ofInt (by omega)],
        rfl, rfl, hsbMC, hsrwMC, hsszMC, hsbaMC, hhl_MC', hH1_MC', hfr_MC', hdp_MC',
        (hbm_L2.trans hbm_pq).mono (fun _ hi => by rcases hi with h1 | ⟨k, _, _, _, _⟩ <;> omega),
        PermOn.trans' hperm' hperm_L2, hok', hH2'_rd⟩
    · rw [cmpOrd_ge_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hn2_0 : n2 = 0 := by omega
      subst hn2_0
      have hH1'_eq : ∀ i, 1 ≤ i → i ≤ K → H1' i = H1 i := by
        intro i hi1 hi2
        have := (hH1_MC' i hi1 hi2).1; have := ((hH1_iff (H1 i)).mp ⟨i, hi1, hi2, rfl⟩).1
        have heq := (hH1_MC' i hi1 hi2).2.symm.trans ((hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hH1_rd i hi1 hi2))
        injection heq with hv; injection hv with _ hbv
        have hti := congrArg BitVec.toInt hbv
        rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
      have hperm_H1 : PermOn H2 H1 K := by
        obtain ⟨σ, hr, hi, he⟩ := hperm_L2
        exact ⟨σ, hr, hi, fun i a b => (he i a b).trans (hH1'_eq _ (hr i a b).1 (hr i a b).2)⟩
      have hfr'_eq : ∀ u < tk.elems, freq1' u = freq1 u := by
        intro u hu
        have heq := (hfr_MC' u hu).2.symm.trans ((hbm_mc.readVal_nat_unchanged hsbL1 (by omega)
          (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfreq1_rd u hu).2)
        injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (hfr_MC' u hu).1, Nat.mod_eq_of_lt (hfreq1_rd u hu).1] at htn; exact htn
      have hdp'_eq : ∀ u < tk.elems, dep1' u = dep1 u := by
        intro u hu
        have heq := (hdp_MC' u hu).2.symm.trans (hdep1_MC u hu).2
        injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (hdp_MC' u hu).1, Nat.mod_eq_of_lt (hdep1_MC u hu).1] at htn; exact htn
      have hok_H2 : HeapOK (smallerNat freq1 dep1) H2 K 0 := by
        intro c hc2 hcl hcp
        have hp_lt := (hH2_rd (c / 2) (by omega) (by omega)).1
        have hc_lt := (hH2_rd c (by omega) hcl).1
        simpa [smallerNat, hfr'_eq _ hp_lt, hfr'_eq _ hc_lt, hdp'_eq _ hp_lt, hdp'_eq _ hc_lt] using hok_L2 c hc2 hcl hcp
      have hbm_1_L2 := hbm_mc.trans hbm_L2
      have hbm0_L2 : BlkMut m mL2 stBid (BuildTreeModByte tk) :=
        (hbm0_L1.trans hbm_1_L2).mono (fun _ hi => by
          rcases hi with h0 | (h1 | h2)
          · exact h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hl3 := buildTree_loop3_vc (os := os) (stVal := stVal) (r_nd0 := r_nd0) (r0Len := r0Len)
        h userExt fpq fgb fgc hctr_pq hctr_gb hctr_gc hsb0 hsrw0 hsbL2 hsrwL2 hsszL2 hsbaL2
        htd0 hopt0 hstat0 hfreq0 hK2 hKle hmc1 hmc_lt hH1_inj hH1_iff hperm_H1 hok_H2
        hfreq1_def hD_prop hhi_zero hdummy_K2 hbm0_L2
        ((hbm_L2.readVal_nat_unchanged hsbMC (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hmc_MC)
        ((hbm_L2.readVal_nat_unchanged (off := 5300) hsbMC (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhl_MC)
        ((hbm_1_L2.readVal_nat_unchanged (off := 5304) hsbL1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hhm_L1)
        hH2_rd
        (fun u hu hfz => (hbm_1_L2.readVal_nat_unchanged hsbL1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hzero_L1 u hu hfz))
        (fun u hu => ⟨(hfreq1_rd u hu).1, (hbm_1_L2.readVal_nat_unchanged hsbL1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hfreq1_rd u hu).2⟩)
        (fun u hu => ⟨(hdep1_MC u hu).1, (hbm_L2.readVal_nat_unchanged hsbMC (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hdep1_MC u hu).2⟩)
        (fun i hi => by
          obtain ⟨fc, dl, hfc, hdl⟩ := hfcdl_L1 i hi
          exact ⟨fc, dl,
            (hbm_1_L2.readVal_nat_unchanged hsbL1 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hfc,
            (hbm_1_L2.readVal_nat_unchanged hsbL1 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdl⟩)
        (fun i hi => by
          obtain ⟨dv, hdv⟩ := hdep_L1 i hi
          exact ⟨dv, (hbm_1_L2.readVal_nat_unchanged hsbL1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdv⟩)
        ((hbm_1_L2.readVal_nat_unchanged (off := 5912) hsbL1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hopt_L1)
        ((hbm_1_L2.readVal_nat_unchanged (off := 5920) hsbL1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hstat_L1)
      dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
        List.any, List.contains, List.elem, Bool.or, List.drop] at hl3
      exact hl3

end Zlib.Proof.TreesBuildTreeLoops
