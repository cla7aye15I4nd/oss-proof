import Zlib.Proof.Gzread.Look.VC.VC25

/-! # `gz_look`, `junk == 0 && avail_in == 0` block:
`{ if (gz_avail(state) == -1) return -1; if (strm->avail_in == 0) return 0; }` (`Zlib.Proof.GzreadLookVC27`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzLookDJInnerList : List AnnStmt :=
  match gzLookDJInner with
  | .block l => l
  | _ => []

theorem gzLook_djInner_block {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {s0 : SymState} (hregs : s0.regs.length = 2) (hstk : s0.stack.length = 0)
    (HB : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K) s0 gzLookDJInnerList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 gzLookDJInner := by
  rcases s0 with ⟨r, stk, m, os⟩
  dsimp only at hregs hstk
  dsimp only [gzLookDJInnerList, gzLookDJInner, gzLookDJIf, gzLookDJList, gzLookDJBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HB ⊢
  simp only [List.drop] at HB ⊢
  rw [vcStmtGen_block_cons_mk, hregs, hstk]
  exact HB

theorem gzLook_djInner {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (Hpre : c.pre m os [.ptr gz 0])
    (Hrv : ∀ rv m' os', c.post m os [.ptr gz 0] rv m' os' → ∃ r, rv = .int .i32 r)
    (HF : ∀ m' os', c.post m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m' os')
    (HR : ∀ r m' os', c.post m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∃ a : Nat, readField? prog.tags m' (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))))
          "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
        (a = 0 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m' os') ∧
        (a ≠ 0 → K.normal { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))),
            gzLookStrmTy), ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' })) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookDJInnerList := by
  dsimp only [gzLookDJInnerList, gzLookDJInner, gzLookDJIf, gzLookDJList, gzLookDJBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_avail ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_avail]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl⟩ := Hrv _ _ _ hpo
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret]
  refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  by_cases hr : r.toInt = -1
  · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    exact HF m' os' hpo
  · refine vcBranch_int_eq_zero (by
      split
      · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
      · rfl) ?_
    obtain ⟨a, hav, ha, HZ, HN⟩ := HR r m' os' hpo hr
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
    unfold vcExprR
    refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
      (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
      (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
      (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha (by decide) rfl ?_
    by_cases h0 : a = 0
    · have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = true := by simp [Sem.cmpOrd, h0]
      simp only [hc0, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_i32 ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact HZ h0
    · have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
      simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      exact vcBranch_int_eq_zero rfl (HN h0)

end Zlib.Proof
