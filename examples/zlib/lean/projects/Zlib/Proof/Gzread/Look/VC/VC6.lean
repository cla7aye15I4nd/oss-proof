import Zlib.Proof.Gzread.Look.VC.VC5

/-! # `gz_look`, `size != 0`, `direct != -1 && junk != 0`: `if (gz_avail(state) == -1) return -1;`
(`Zlib.Proof.GzreadLookVC6`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_avail {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_avail.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_avail, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

/-- `GzAvailPre` for the `gz_avail(state)` call of `gz_look` (buffers allocated, `how == LOOK`). -/
theorem gzLook_availPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gz : BlockId}
    {sz : Nat} (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0) :
    GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] := by
  obtain ⟨gw, hargs, hstep, hhow, _⟩ := hp
  refine ⟨gw, sz, hargs, hstep, ?_, Nat.pos_of_ne_zero hs0, fun how hh => ?_⟩
  · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; rw [← hargs]; exact hsz
  · rw [hhow] at hh; cases hh; decide

theorem gzLook_main_avail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (Hpre : c.pre m os [.ptr gz 0])
    (Hrv : ∀ rv m' os', c.post m os [.ptr gz 0] rv m' os' → ∃ r, rv = .int .i32 r)
    (HF : ∀ m' os', c.post m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m' os')
    (HR : ∀ r m' os', c.post m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } (gzLookBodyList.drop 4)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 3) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HR ⊢
  simp only [List.drop] at HR ⊢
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
    exact HR r m' os' hpo hr

end Zlib.Proof
