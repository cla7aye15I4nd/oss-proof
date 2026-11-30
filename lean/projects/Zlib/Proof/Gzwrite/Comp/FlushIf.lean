import Zlib.Proof.Gzwrite.Comp.Iter
import Zlib.Proof.Gzwrite.Comp.VC4
import Zlib.Proof.Gzwrite.Comp.DirWrite

/-! # `gz_comp`, segment 5c: the pending-output test
`if (strm->avail_out == 0 || (flush != Z_NO_FLUSH && (flush != Z_FINISH || ret == Z_STREAM_END)))`
(`Zlib.Proof.GzwriteCompFlushIf`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_i32_cmpne_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .ne ∨ op = .eq) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt = true then (1 : BitVec IntKind.i32.bits) else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

theorem cmpOrd_ne_toInt (a b : BitVec 32) : (Sem.cmpOrd .ne a.toInt b.toInt = true) ↔ a ≠ b := by
  simp only [Sem.cmpOrd, bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.toInt_inj]

theorem cmpOrd_eq_toInt (a b : BitVec 32) : (Sem.cmpOrd .eq a.toInt b.toInt = true) ↔ a = b := by
  simp only [Sem.cmpOrd, beq_iff_eq, decide_eq_true_eq, BitVec.toInt_inj]

/-- The pending-output block (the `then` branch). -/
def gzCompFlushBlock (cfg : AnnConfig) : AnnStmt :=
  match gzCompFlushStmt cfg with
  | .ifStmt _ t _ => t
  | _ => .nop

/-- The pending-output condition. -/
def GzFlushCond (ao : Nat) (flush r : BitVec 32) : Prop :=
  ao = 0 ∨ (flush ≠ BitVec.ofInt 32 0 ∧ (flush ≠ BitVec.ofInt 32 4 ∨ r = BitVec.ofInt 32 1))

theorem gzComp_flushIf {prog : Prog} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    {gEnv : Env} {contracts : ContractEnv} {kf : ContPost} {gz : BlockId} {flush r : BitVec 32} {m : Mem}
    {os : OSState} {put hv writ : Val} {vn : FieldVals} {ao : Nat}
    (hstv : StructAt prog.tags m gz 136 zStreamSchema true vn)
    (hvao : vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao))) (hao : ao < 2 ^ 32)
    (HT : GzFlushCond ao flush r →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os }
        (gzCompFlushBlock cfg))
    (HF : ¬ GzFlushCond ao flush r →
      kf.normal { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
      { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os }
      (gzCompFlushStmt cfg) := by
  have hna : (BitVec.ofNat 32 ao).toNat = ao := Nat.mod_eq_of_lt hao
  unfold gzCompFlushBlock at HT
  unfold gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList at HT ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HT ⊢
  simp only [List.drop, hjoins, hgl, hl1] at HT ⊢
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine sh_vcExprR_arrow hstv rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) hvao ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_eq0_val hna rfl ?_
  refine vcBranch_ite_i32 (fun h0 => vcBranch_int_ne_zero (by decide) (HT (Or.inl (of_decide_eq_true h0)))) (fun h0 => ?_)
  have ha0 : ao ≠ 0 := fun he => h0 (decide_eq_true he)
  rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_cmpne_w (Or.inl rfl) ?_
  refine vcBranch_ite_i32 (fun hf0 => ?_) (fun hf0 => ?_)
  · have hf0' : flush ≠ BitVec.ofInt 32 0 := (cmpOrd_ne_toInt _ _).mp hf0
    rw [vcExprR_paren_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_cmpne_w (Or.inl rfl) ?_
    refine vcBranch_ite_i32 (fun hf4 => ?_) (fun hf4 => ?_)
    · have hc : GzFlushCond ao flush r := Or.inr ⟨hf0', Or.inl ((cmpOrd_ne_toInt _ _).mp hf4)⟩
      exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HT hc)))
    · rw [vcExprR_binary_mk, vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      refine vcBinary_i32_cmpne_w (Or.inr rfl) ?_
      refine vcBranch_ite_i32 (fun hr1 => ?_) (fun hr1 => ?_)
      · have hc : GzFlushCond ao flush r := Or.inr ⟨hf0', Or.inr ((cmpOrd_eq_toInt _ _).mp hr1)⟩
        exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HT hc)))
      · have hc : ¬ GzFlushCond ao flush r := by
          rintro (h1 | ⟨_, h2 | h2⟩)
          · exact ha0 h1
          · exact hf4 ((cmpOrd_ne_toInt _ _).mpr h2)
          · exact hr1 ((cmpOrd_eq_toInt _ _).mpr h2)
        exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF hc)))
  · have hc : ¬ GzFlushCond ao flush r := by
      rintro (h1 | ⟨h2, _⟩)
      · exact ha0 h1
      · exact hf0 ((cmpOrd_ne_toInt _ _).mpr h2)
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF hc))

end Zlib.Proof
