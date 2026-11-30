import Zlib.Proof.Gzread.Load.VC10

/-! # `gz_load` post-loop statements (`Zlib.Proof.GzreadLoadVC11`)

`if (ret < 0) {...} if (ret == 0) state->eof = 1; return 0;` for a loop-exit state, with the
error block (`gzLoadErrBlock`) and the two normal returns as hypotheses. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `if (ret < 0)` block. -/
def gzLoadErrBlock (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  match ((gzLoadBodyList inv meas).drop 6).head? with
  | some (.ifStmt _ b _) => b
  | _ => .nop

/-- Store of an `int` into a typed `int` cell. -/
theorem vcAssignPlaceFinish_i32_cell {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : TypedCell prog.tags s.mem (.ptr b off) (.int .i32)) (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hk : ∀ m', Sem.writeVal s.mem b off (.int .i32) (.int .i32 v) = some m' →
      K (.int .i32 v) (.int .i32) { s with mem := m' } mv ((b, off, sizeofTy prog.tags (.int .i32)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b off (.int .i32) (.int .i32 v) (.int .i32) K := by
  obtain ⟨b', off', blk, hp, hb, hrw, hin, hal⟩ := hc
  cases hp
  have hin' : Mem.inBounds blk off IntKind.i32.bytes = true := by
    have : sizeofTy prog.tags (.int .i32) = IntKind.i32.bytes := by rw [sizeofTy_int]
    rw [← this]; exact hin
  have hal' : Mem.isAligned blk off IntKind.i32.align = true := by
    have : alignofTy prog.tags (.int .i32) = IntKind.i32.align := by rw [alignofTy_int]
    rw [← this]; exact hal
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .i32) (v := .int .i32 v) rfl rfl hb hrw hal' hin' rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine vcCast_i32 ⟨⟨_, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

theorem gzLoad_postLoop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {kTop : ContPost}
    {gz bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {g : Val} {rv : BitVec 32}
    {mf : Mem} {osf : OSState}
    (HErr : rv.toInt < 0 → ∀ K : ContPost, K.onReturn = kTop.onReturn →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g (.int .i32 rv)) [] mf osf)
        (gzLoadErrBlock (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)))
    (Hpos : 0 < rv.toInt → kTop.onReturn (.int .i32 0) mf osf)
    (Heof : rv.toInt = 0 → StructAt prog.tags mf gz 0 gzStateSchema true FieldVals.empty ∧
      ∀ mf', Sem.writeVal mf gz (Int64.ofInt (Int64.toInt 0 + ((88 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mf' →
        kTop.onReturn (.int .i32 0) mf' osf) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) kTop
      (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g (.int .i32 rv)) [] mf osf)
      ((gzLoadBodyList (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)).drop 6) := by
  have HErr' := HErr
  simp only [gzLoadErrBlock, gzLoadBodyList, gzLoadCfg, gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.head?, List.contains, List.elem, List.any, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at HErr' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast, CTy.decay]
  have h0 : (BitVec.ofInt 32 0 : BitVec 32).toInt = 0 := by decide
  refine vcBinary_i32_cmp2_gr (Or.inl rfl) ?_
  split
  · rename_i hc
    refine vcBranch_int_ne_zero (by decide) ?_
    have hlt : rv.toInt < 0 := by
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc
      change rv.toInt < (BitVec.ofInt 32 0 : BitVec 32).toInt at hc
      rw [h0] at hc; exact hc
    exact HErr' hlt _ rfl
  · rename_i hc
    have hge : 0 ≤ rv.toInt := by
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc
      change ¬ rv.toInt < (BitVec.ofInt 32 0 : BitVec 32).toInt at hc
      rw [h0] at hc; omega
    refine vcBranch_int_eq_zero rfl ?_
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    simp only [Sem.ofIntCast, CTy.decay]
    refine vcBinary_i32_cmp2_gr (Or.inr rfl) ?_
    split
    · rename_i hc2
      have heq : rv.toInt = 0 := by
        simp only [Sem.cmpOrd, decide_eq_true_eq] at hc2
        change (rv.toInt == (BitVec.ofInt 32 0 : BitVec 32).toInt) = true at hc2
        rw [h0] at hc2; exact beq_iff_eq.mp hc2
      obtain ⟨hcell, hk⟩ := Heof heq
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_expr_mk]
      refine vcExprDiscard_assign_arrow_gzState h rfl (by simp) (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) rfl ?_
      rw [vcExprR_lit_mk]
      refine gzState_vc_write hcell (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)).1
        rfl rfl rfl (fun _ hp => by cases hp) (vcCast_i32 ⟨vst_int _, fun mf' hw _ _ => ?_⟩)
      try dsimp only
      rw [vcStmtListGen_singleton_mk]
      exact gzLoad_return0 (hk mf' hw)
    · rename_i hc2
      have hne : rv.toInt ≠ 0 := by
        simp only [Sem.cmpOrd, decide_eq_true_eq] at hc2
        change ¬ (rv.toInt == (BitVec.ofInt 32 0 : BitVec 32).toInt) = true at hc2
        rw [h0] at hc2; exact fun he => hc2 (beq_iff_eq.mpr he)
      refine vcBranch_int_eq_zero rfl ?_
      try dsimp only
      rw [vcStmtListGen_singleton_mk]
      exact gzLoad_return0 (Hpos (by omega))

end Zlib.Proof
