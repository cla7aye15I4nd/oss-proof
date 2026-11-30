import Zlib.Proof.Gzread.Dc.Loop
import Zlib.Proof.Gzread.Look.VC.VC6

/-! # `gz_decomp` iteration, segment (a): `if (strm->avail_in == 0 && gz_avail(state) == -1) { ret = state->err; break; }`
(`Zlib.Proof.GzreadDcIterA`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The statements of the loop body (it contains no loop annotation). -/
def gzdIterList : List AnnStmt :=
  match gzrDecompLoopBody (fun _ _ _ => True) (fun _ => 0) with
  | .block l => l
  | _ => []

theorem gzd_body_eq (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    gzrDecompLoopBody inv meas = .block gzdIterList := rfl

/-- Block-exit continuation of the loop body (4 registers, empty stack). -/
def gzdBlkK (K : ContPost) : ContPost :=
  { normal := fun s' => K.normal (s'.exitBlock 4 0)
    onBreak := fun s' => K.onBreak (s'.exitBlock 4 0)
    onContinue := fun s' => K.onContinue (s'.exitBlock 4 0)
    onReturn := K.onReturn
    onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock 4 0) }

theorem gzd_iter_block {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {K : ContPost}
    {gz : BlockId} {had ret : Val} {m : Mem} {os : OSState}
    (H : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzdBlkK K)
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } gzdIterList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzrDecompLoopBody inv meas) := by
  obtain ⟨x, xs, e⟩ : ∃ x xs, gzdIterList = x :: xs := ⟨_, _, rfl⟩
  rw [gzd_body_eq, e, vcStmtGen_block_cons_mk]
  rw [e] at H
  exact H

theorem gzd_exitBlock4 (gz : BlockId) (had ret : Val) (m : Mem) (os : OSState) :
    ({ regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } : SymState).exitBlock 4 0 =
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } := by
  rw [symState_exitBlock_mk]; rfl

/-- The then-block `{ ret = state->err; break; }` of segment (a). -/
theorem gzd_segA_then {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {vals : FieldVals} {e : Int}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hve : vals "err" = some (.int .i32 (BitVec.ofInt 32 e)))
    (HK : K.onBreak { regs := gzrDecompRegs gz had (.int .i32 (BitVec.ofInt 32 e)), stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os }
      (.block [.expr (.assign .eq (.var "ret") (.arrow (.var "state") "err")), .breakStmt]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) hve ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  exact HK

/-- Segment (a). `HF`: `gz_avail` returned `-1` (then-block `ret = state->err; break;`); `HR`: it returned
another value; `HN`: `avail_in != 0` (no call). -/
theorem gzd_segA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {a : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (HN : a ≠ 0 → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzdIterList.drop 1))
    (Hpre : a = 0 → c.pre m os [.ptr gz 0])
    (Hrv : ∀ rv m' os', c.post m os [.ptr gz 0] rv m' os' → ∃ r, rv = .int .i32 r)
    (HF : a = 0 → ∀ m' os', c.post m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      ∃ vals e, StructAt prog.tags m' gz 0 gzStateSchema true vals ∧
        vals "err" = some (.int .i32 (BitVec.ofInt 32 e)) ∧
        K.onBreak { regs := gzrDecompRegs gz had (.int .i32 (BitVec.ofInt 32 e)), stack := [], mem := m', os := os' })
    (HR : a = 0 → ∀ r m' os', c.post m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz had ret, stack := [], mem := m', os := os' } (gzdIterList.drop 1)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } gzdIterList := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp] at HN HR ⊢
  simp only [List.drop, ↓reduceIte] at HN HR ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha (by decide) rfl ?_
  by_cases h0 : a ≠ 0
  · have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
    rw [hc0]
    refine vcBranch_int_eq_zero rfl ?_
    refine vcBranch_int_eq_zero rfl ?_
    exact HN h0
  have h0' : a = 0 := Classical.byContradiction h0
  have hc0 : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = true := by simp [Sem.cmpOrd, h0']
  rw [hc0]
  refine vcBranch_int_ne_zero (by decide) ?_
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
  refine ⟨Hpre h0', fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl⟩ := Hrv _ _ _ hpo
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret]
  refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  by_cases hr : r.toInt = -1
  · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨vals, e, hsat, hve, HK⟩ := HF h0' m' os' hpo
    exact gzd_segA_then h hsat hve HK
  · refine vcBranch_int_eq_zero (by
      split
      · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
      · rfl) ?_
    refine vcBranch_int_eq_zero rfl ?_
    exact HR h0' r m' os' hpo hr

end Zlib.Proof.GzreadDc
