import Zlib.Proof.Gzread.Load.VC2

/-! # `gz_load` loop body after `read` (`Zlib.Proof.GzreadLoadVC3`)

`if (ret <= 0) break; *have += (unsigned)ret;` in both modes, with the `break` and fall-through
continuations as hypotheses. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_i32_le_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .le a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .le (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  exact ⟨trivial, hk⟩

theorem vcBinary_u32_add_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a + b)) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) + BitVec.ofInt 32 (↑b.toNat) = a + b by simp) ▸ hk

/-- `*x op= rhs` for a register pointer `x`. -/
theorem vcExprDiscard_assign_deref_reg_op {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String}
    {op : AssignOp} {rhs : CExpr} {b : BlockId} {off : Int64} {el : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hx : s.regs.lookup x = some (.ptr b off, .ptr el)) (hnmv : x ∉ mv) (hagg : isAggTy el = false)
    (hk : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b off el rval rty fun _ _ s3 mv3 mh3 => K s3 mv3 mh3) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.deref (.var x)) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR; rw [hx]
  refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  simp only [CTy.decay, CTy.unqual, hagg, Bool.false_eq_true, ↓reduceIte]
  exact hk

/-- Segment 3 (both modes): `if (ret <= 0) break; *have += (unsigned)ret;`. -/
theorem gzLoad_body_tail {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {k : ContPost}
    {mc : Mem} {osc : OSState} {gz bb : BlockId} {bo : Nat} {len hv gv rv : BitVec 32} {hb : BlockId} {hoff : Int64}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hhv : Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv))
    (hcell : TypedCell prog.tags mc (.ptr hb hoff) (.int .u32))
    (Hbreak : rv.toInt ≤ 0 →
      k.onBreak (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 rv))
        [] mc osc))
    (Hnext : 0 < rv.toInt → ∀ m', Sem.writeVal mc hb hoff (.int .u32) (.int .u32 (hv + rv)) = some m' →
      k.normal (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 rv))
        [] m' osc)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 rv),
        stack := [], mem := mc, os := osc }
      ((gzLoadLoopBody inv meas).drop 3) := by
  simp only [gzLoadLoopBody, gzLoadBodyList, gzLoadCfg, gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.head?, List.contains, List.elem, List.any, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  -- `if (ret <= 0) break;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast, CTy.decay]
  refine vcBinary_i32_le_gr ?_
  split
  · rename_i hc
    have hle : rv.toInt ≤ 0 := by
      have h0 : (BitVec.ofInt 32 0 : BitVec 32).toInt = 0 := by decide
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc; exact h0 ▸ hc
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_breakStmt_mk]
    exact Hbreak hle
  · rename_i hc
    have hlt : 0 < rv.toInt := by
      have h0 : (BitVec.ofInt 32 0 : BitVec 32).toInt = 0 := by decide
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc
      change ¬ rv.toInt ≤ (BitVec.ofInt 32 0 : BitVec 32).toInt at hc
      rw [h0] at hc; omega
    refine vcBranch_int_eq_zero rfl ?_
    try dsimp only
    -- `*have += (unsigned)ret;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_deref_reg_op rfl (by simp) rfl ?_
    unfold vcExprR; unfold vcExprR
    dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine vcCast_i32_to_u32 ?_
    obtain ⟨b', off', blk, hp, hbm, hrw, hin, hal⟩ := hcell
    cases hp
    unfold vcAssignPlaceFinish
    refine ⟨⟨blk, hbm⟩, fun _ hp => (by cases hp), ?_⟩
    simp only [Sem.assignOpToBin?]
    rw [hhv]
    refine vcBinary_u32_add_gr (vcCast_u32 ⟨vst_int _, ?_⟩)
    have hin' : Mem.inBounds blk hoff IntKind.u32.bytes = true := by
      have : sizeofTy prog.tags (.int .u32) = IntKind.u32.bytes := by rw [sizeofTy_int]
      rw [← this]; exact hin
    have hal' : Mem.isAligned blk hoff IntKind.u32.align = true := by
      have : alignofTy prog.tags (.int .u32) = IntKind.u32.align := by rw [alignofTy_int]
      rw [← this]; exact hal
    obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .u32) (v := .int .u32 (hv + rv)) rfl rfl hbm hrw hal' hin' rfl
    rw [hm']
    exact Hnext hlt m' hm'

/-- The loop condition `*have < len`. -/
theorem gzLoad_cond {prog : Prog} {gEnv : Env} {contracts : ContractEnv}
    {mc : Mem} {osc : OSState} {gz bb : BlockId} {bo : Nat} {len hv : BitVec 32} {hb : BlockId} {hoff : Int64}
    {g r : Val} {Kt Kf : SymState → Prop}
    (hhv : Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv)) (hhb : (mc.blocks hb).isSome = true)
    (ht : hv.toNat < len.toNat →
      Kt (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mc osc))
    (hf : ¬ hv.toNat < len.toNat →
      Kf (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mc osc)) :
    vcExprR prog zlibPointerConfig contracts gEnv
      (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mc osc) [] []
      (.binary .lt (.deref (.var "have")) (.var "len"))
      (fun vc _ s3 _ _ => vcBranch vc (Kt s3) (Kf s3)) := by
  rw [vcExprR_binary_mk]
  unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  unfold vcReadDerefPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, Option.isSome_iff_exists.mp hhb, fun _ hp => (by cases hp), ?_⟩
  rw [hhv]
  unfold vcExprR
  dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  refine vcBinary_u32_cmp_gr (Or.inr rfl) ?_
  split
  · rename_i hc
    refine vcBranch_int_ne_zero (by decide) (ht ?_)
    simpa [Sem.cmpOrd] using hc
  · rename_i hc
    refine vcBranch_int_eq_zero rfl (hf ?_)
    simpa [Sem.cmpOrd] using hc

end Zlib.Proof
