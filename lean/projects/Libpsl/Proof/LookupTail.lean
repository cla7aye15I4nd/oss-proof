import Libpsl.Proof.LookupEnd

/-! Completion of a label and transfer to its child offset. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem assign_pos {prog : Prog} {bt : BlockId} {baseEnv : Env}
    {specs : SpecEnv prog strictPointerConfig libcExt} (V : LkVars) (dc : BitVec IntKind.i32.bits)
    {m : Mem} {os : OSState} {p o j : Nat} {mb : Val} (hd : V.Distinct bt)
    (hs : V.State bt m p o j mb) (k : ContPost)
    (hk : ∀ m', Frame m m' V.cells → V.State bt m' o o j mb →
      k.normal {regs := V.bregs dc, stack := V.stk, mem := m', os := os}) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os}
      (.expr (.assign .eq (.var "pos") (.var "offset"))) := by
  obtain ⟨hg, hkey, ht, hP, hO, hK, hM, hmb, _, ho, hj⟩ := hs
  obtain ⟨hpo, hpk, hpm, -, -, -, hdis⟩ := hd
  obtain ⟨hpg, hpkey, hpt⟩ := hdis V.pB (by simp [LkVars.cells])
  obtain ⟨m', hw, hc, hn, he, hh⟩ := hP.write (pb := V.gb) (po := Int64.ofInt (V.g0.toInt + o)) rfl rfl
  have hf := Frame.of_write (cs := V.cells) (by simp [LkVars.cells]) hn he hh
  have st' : V.State bt m' o o j mb := ⟨hg.of_blocks_eq (he _ (Ne.symm hpg)),
    hkey.of_blocks_eq (he _ (Ne.symm hpkey)), ht.of_blocks_eq (he _ (Ne.symm hpt)), hc,
    Cell.of_blocks_eq (he _ (Ne.symm hpo)) hO, Cell.of_blocks_eq (he _ (Ne.symm hpk)) hK,
    Cell.of_blocks_eq (he _ (Ne.symm hpm)) hM, hmb, ho, ho, hj⟩
  simp only [LkVars.bregs, LkVars.regs, LkVars.stk, u8p, i8p]
  iterate 4 vc_unfold
  obtain ⟨bo, hbo, _, _, _, hrd⟩ := hO
  refine ⟨⟨bo, hbo⟩, ?_⟩
  rw [hrd prog.tags]
  simp only [bp]
  iterate 4 vc_unfold
  obtain ⟨bp', hbp, _⟩ := hP
  refine ⟨⟨bp', hbp⟩, ?_⟩
  rw [hw]
  exact ⟨by simp [ValScalarTyped, CTy.unqual], hk _ hf st'⟩

theorem tail_vc {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (hD : V.Distinct bt) {m3 : Mem} {os : OSState} {n p1 o1 : Nat}
    {dc : BitVec IntKind.i32.bits} {r : RegEnv} {stk : Env} {mem : Mem} {os' : OSState}
    (hmid : V.Mid bt m3 os dc p1 o1 { regs := r, stack := stk, mem := mem, os := os' })
    (hmc : (V.L - o1) * (V.L + 1) + (V.L - p1) < n)
    (hmd : ∀ o2, o1 < o2 → o2 ≤ V.L → (V.L - o2) * (V.L + 1) + (V.L - o2) < n)
    (k : ContPost)
    (hk : ∀ dc' s', V.Next bt m3 os (V.bregs dc') n s' → k.onContinue s' ∧ k.normal s')
    (hk_ret : ∀ r m', V.RetOK m3 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtListGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      { regs := r, stack := stk, mem := mem, os := os' } tailAnn := by
  obtain ⟨rfl, rfl, rfl, hstk, hfr, o, j, mbv, hst, hdc⟩ := hmid
  have hrestart : ∀ m', MemUnchanged mem m' → dc = 0 →
      V.Next bt m3 os' (V.bregs dc) n {regs := V.bregs dc, stack := V.stk, mem := m', os := os'} := by
    intro m' hm hzero
    have he : o = o1 := by
      rcases hdc with ⟨_, he⟩ | ⟨hone, _⟩
      · exact he
      · rw [hzero] at hone
        contradiction
    have hf := Frame.of_memUnchanged V.cells hm
    exact ⟨rfl, rfl, rfl, hstk.of_frame hf, hfr.trans hf, p1, o, j, mbv,
      hst.of_blocks (fun b _ => hm.2 b), he ▸ hmc⟩
  have hoo : o1 ≤ o := by rcases hdc with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [tailAnn, vcStmtListGen_cons_mk, if3Ann, vcStmtGen_ifStmt_none_mk]
  apply key_test V dc hst true
  by_cases he : j = V.KL
  · rw [decide_eq_true he]
    apply walk_branch_one
    apply end_key hP hno hS V dc hstk hfr hst
    · intro m' hm hz
      exact (hk dc _ (hrestart m' hm hz)).1
    · exact hk_ret
  · rw [decide_eq_false he]
    apply walk_branch_zero
    dsimp only
    rw [vcStmtListGen_cons_mk, if6Ann, vcStmtGen_ifStmt_none_mk]
    have hj : j < V.KL := by have := hst.2.2.2.2.2.2.2.2.2.2; omega
    apply match_guard hP hno hS V dc true hst hj
    · intro m1 hm
      apply walk_branch_one
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk,
        vcExprR_var_mk]
      simp only [LkVars.bregs]
      iterate 3 vc_unfold
      refine ⟨fun _ => ?_, fun hz => ?_⟩
      · simp only [negOne]
        vc_unfold
        have fr := Frame.of_memUnchanged V.cells hm
        exact ⟨by decide, hk_ret _ _ (retOK_walk (hstk.of_frame fr) (hfr.trans fr))⟩
      · have hnext := hrestart _ hm (by simpa using hz)
        simpa [SymState.exitBlock, LkVars.bregs, LkVars.stk] using (hk dc _ hnext).1
    · intro m1 hm ho
      apply walk_branch_zero
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
      have st1 := hst.of_blocks (fun b _ => hm.2 b)
      have fr1 := Frame.of_memUnchanged V.cells hm
      apply advance_call hP hno hS V dc hD st1 ho hj
      intro m2 j2 mb2 fr2 st2
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      apply assign_pos V dc hD st2
      intro m' fr3 st'
      have fr := (fr1.trans fr2).trans fr3
      obtain ⟨-, -, -, -, -, -, -, -, _, ho', -⟩ := id st'
      exact (hk dc {regs := V.bregs dc, stack := V.stk, mem := m', os := os'} ⟨rfl, rfl, rfl, hstk.of_frame fr, hfr.trans fr, _, _, _, _, st',
        hmd _ (by omega) ho'⟩).2

end Libpsl.Proof
