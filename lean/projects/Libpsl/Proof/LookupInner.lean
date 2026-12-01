import Libpsl.Proof.LookupGuard

/-! Safety and termination of the byte-by-byte walk inside a label. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem retOK_walk {V : LkVars} {m0 m : Mem} (hs : V.Stacked m) (hf : Frame m0 m V.cells) :
    V.RetOK m0 (m.freeStack (V.stk.map (·.2.1))) := by
  have he : ∀ c, c ∈ V.stk.map (·.2.1) ↔ c ∈ V.cells := by
    intro c
    simp [LkVars.stk, LkVars.cells, or_comm, or_left_comm]
  apply retOK_of_free (extra := []) (fun c => by simpa using he c) hf
    (fun c hc => hs c ((he c).mp hc)) (by simp)

theorem return_minus_one {prog : Prog} {baseEnv : Env} {specs : SpecEnv prog strictPointerConfig libcExt}
    {V : LkVars} {m0 m : Mem} {os : OSState} {regs : RegEnv} (hs : V.Stacked m)
    (hf : Frame m0 m V.cells) (k : ContPost)
    (hk : ∀ r m', V.RetOK m0 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := regs, stack := V.stk, mem := m, os := os} (.returnStmt (some negOne)) := by
  simp only [negOne]
  vc_unfold
  exact ⟨by decide, hk _ _ (retOK_walk hs hf)⟩

private theorem bp_index_eq {m : Mem} {b : BlockId} {base : Int64} {L i j : Nat}
    (hg : Region m b base L) (hi : i ≤ L) (hj : j ≤ L) (he : bp b base i = bp b base j) : i = j := by
  have he' := congrArg Int64.toInt (Val.ptr.inj he).2
  rw [hg.toInt hi, hg.toInt hj] at he'
  omega

theorem inner_loop {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) {m0 m : Mem} {os : OSState} {p o j : Nat} {mb : Val} (hD : V.Distinct bt)
    (hstack : V.Stacked m) (hf0 : Frame m0 m V.cells) (st0 : V.State bt m p o j mb) (k : ContPost)
    (hk : ∀ m' o' j' mb', o ≤ o' → V.Stacked m' → Frame m0 m' V.cells → V.State bt m' p o' j' mb' →
      k.normal {regs := V.bregs 1, stack := V.stk, mem := m', os := os})
    (hret : ∀ r m', V.RetOK m0 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.bregs 1, stack := V.stk, mem := m, os := os} (innerLoopAnn bt) := by
  rw [innerLoopAnn, vcStmtGen_whileLoop_mk]
  refine ⟨⟨rfl, rfl, rfl, rfl, V, p, o, o, j, mb, rfl, rfl, hD, hstack, Frame.refl _ _,
    st0.2.2.2.1, st0.2.2.2.2.1, Nat.le_refl _, st0⟩, ?_⟩
  rintro n ⟨regs, stk, mx, osx⟩ ⟨hrx, hsx, hosx, hnx, W, px, oi, ox, jx, mbx, hr, hs, _, hsk, hf,
    hpos, hoff, hle, st⟩
  dsimp only at hrx hsx hosx hnx hr hs hsk hf hpos hoff st ⊢
  subst regs stk osx n
  have he := LkVars.eq_of_layout (congrArg List.tail hr) hs st0.2.1 st.2.1
  subst W
  obtain ⟨-, -, -, hp0, ho0, -, -, -, hpL, hoL, -⟩ := id st0
  obtain ⟨-, -, -, -, -, -, -, -, hpx, hox, -⟩ := id st
  have := bp_index_eq st0.1 hpL hpx (hp0.val_eq hpos)
  subst px
  have := bp_index_eq st0.1 hoL (Nat.le_trans hle hox) (ho0.val_eq hoff)
  subst oi
  apply walk_guard hP hno hS V 1 false st
  · intro m1 hm1 hj
    apply walk_branch_one
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    have st1 := st.of_blocks (fun b _ => hm1.2 b)
    have hf1 := hf.trans (Frame.of_memUnchanged V.cells hm1)
    apply match_guard hP hno hS V 1 false st1 hj
    · intro m2 hm2
      apply walk_branch_one
      have hf2 := hf1.trans (Frame.of_memUnchanged V.cells hm2)
      apply return_minus_one (hstack.of_frame hf2) (hf0.trans hf2)
      exact hret
    · intro m2 hm2 ho
      apply walk_branch_zero
      dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      have st2 := st1.of_blocks (fun b _ => hm2.2 b)
      have hf2 := hf1.trans (Frame.of_memUnchanged V.cells hm2)
      apply advance_call hP hno hS V 1 hD st2 ho hj
      intro m3 j3 mb3 hf3 st3
      have htotal := hf2.trans hf3
      dsimp only
      simp only [symState_exitBlock_mk, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil,
        freeStack_nil, ↓reduceIte]
      refine ⟨?_, rfl, rfl, rfl, rfl, V, p, o, ox + 1, j3, mb3, rfl, rfl, hD, hstack.of_frame htotal,
        htotal, hp0, ho0, by omega, st3⟩
      rw [LkVars.inner_measure 1 st3, LkVars.inner_measure 1 st]
      omega
  · intro m1 hm
    apply walk_branch_zero
    have hf1 := hf.trans (Frame.of_memUnchanged V.cells hm)
    exact hk _ _ _ _ hle (hstack.of_frame hf1) (hf0.trans hf1) (st.of_blocks (fun b _ => hm.2 b))

end Libpsl.Proof
