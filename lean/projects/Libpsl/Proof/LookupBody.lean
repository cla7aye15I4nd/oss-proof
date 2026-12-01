import Libpsl.Proof.LookupOuter
import Libpsl.Proof.LookupTail

/-! One pass over an edge in the lookup graph. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

private theorem init_dc {prog : Prog} {baseEnv : Env} {specs : SpecEnv prog strictPointerConfig libcExt}
    (V : LkVars) {m : Mem} {os : OSState} (k : ContPost)
    (h : k.normal {regs := V.bregs 0, stack := V.stk, mem := m, os := os}) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.regs, stack := V.stk, mem := m, os := os}
      (.decl {name := "did_consume", ty := .int .i32, init? := some (.expr (.lit 0))}) := by
  simp only [LkVars.regs, LkVars.stk]
  iterate 4 vc_unfold
  exact ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, ⟨_, rfl⟩, fun _ he => he ▸ h⟩

private theorem set_dc {prog : Prog} {baseEnv : Env} {specs : SpecEnv prog strictPointerConfig libcExt}
    (V : LkVars) {m : Mem} {os : OSState} (k : ContPost)
    (h : k.normal {regs := V.bregs 1, stack := V.stk, mem := m, os := os}) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.bregs 0, stack := V.stk, mem := m, os := os}
      (.expr (.assign .eq (.var "did_consume") (.lit 1))) := by
  simp only [LkVars.bregs, LkVars.regs, LkVars.stk]
  iterate 4 vc_unfold
  exact ⟨⟨_, rfl⟩, fun _ he => he ▸ h⟩

private theorem exit_bregs (V : LkVars) (dc dc0 : BitVec IntKind.i32.bits) (m : Mem) (os : OSState) :
    ({regs := V.bregs dc, stack := V.stk, mem := m, os := os} : SymState).exitBlock
        (V.bregs dc0).length V.stk.length = {regs := V.bregs dc, stack := V.stk, mem := m, os := os} := by
  simp [SymState.exitBlock, LkVars.bregs]

private theorem first_if {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) {m0 m : Mem} {os : OSState} {p o j n : Nat} {mb : Val} (hD : V.Distinct bt)
    (hstk : V.Stacked m) (hf : Frame m0 m V.cells) (hst : V.State bt m p o j mb)
    (hm : (V.L - o) * (V.L + 1) + (V.L - p) < n) (k : ContPost)
    (hn : ∀ dc s, V.Mid bt m0 os dc p o s → k.normal s)
    (hc : ∀ s, V.Next bt m0 os (V.bregs 0) n s → k.onContinue s)
    (hr : ∀ r m', V.RetOK m0 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.bregs 0, stack := V.stk, mem := m, os := os} (if0Ann bt) := by
  rw [if0Ann, vcStmtGen_ifStmt_none_mk]
  apply walk_guard hP hno hS V 0 true hst
  · intro m1 hm1 hj
    apply walk_branch_one
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    have st1 := hst.of_blocks (fun b _ => hm1.2 b)
    have fr1 := Frame.of_memUnchanged V.cells hm1
    apply match_guard hP hno hS V 0 false st1 hj
    · intro m2 hm2
      apply walk_branch_one
      rw [vcStmtGen_continueStmt_mk]
      dsimp only
      rw [exit_bregs]
      have fr := fr1.trans (Frame.of_memUnchanged _ hm2)
      exact hc _ ⟨rfl, rfl, rfl, hstk.of_frame fr, hf.trans fr, p, o, j, mb,
        st1.of_blocks (fun b _ => hm2.2 b), hm⟩
    · intro m2 hm2 ho
      apply walk_branch_zero
      dsimp only
      rw [vcStmtListGen_cons_mk]
      apply set_dc V
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
      have st2 := st1.of_blocks (fun b _ => hm2.2 b)
      have fr2 := fr1.trans (Frame.of_memUnchanged _ hm2)
      apply advance_call hP hno hS V 1 hD st2 ho hj
      intro m3 j3 mb3 fr3 st3
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      have fr := fr2.trans fr3
      apply inner_loop hP hno hS V hD (hstk.of_frame fr) (hf.trans fr) st3
      · intro m4 o4 j4 mb4 hle hs4 hf4 st4
        dsimp only
        rw [exit_bregs]
        exact hn 1 _ ⟨rfl, rfl, rfl, hs4, hf4, o4, j4, mb4, st4, Or.inr ⟨rfl, by omega⟩⟩
      · exact hr
  · intro m1 hm1
    apply walk_branch_zero
    have fr := Frame.of_memUnchanged V.cells hm1
    exact hn 0 _ ⟨rfl, rfl, rfl, hstk.of_frame fr, hf.trans fr, o, j, mb,
      hst.of_blocks (fun b _ => hm1.2 b), Or.inl ⟨rfl, rfl⟩⟩

theorem body_valid {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt) : BodyValid prog specs bt baseEnv := by
  intro V m0 m os p o j n mb k hd hstk hf st hm hmd hnext hret
  have hdone : ∀ dc s, V.Next bt m0 os (V.bregs dc) n s →
      k.onContinue (s.exitBlock V.regs.length V.stk.length) ∧ k.normal (s.exitBlock V.regs.length V.stk.length) := by
    rintro dc ⟨rs, stk, mx, osx⟩ ⟨hr, hs, hos, hsk, hfr, witness⟩
    dsimp only at hr hs hos hsk hfr witness
    subst rs stk osx
    have he : ({regs := V.bregs dc, stack := V.stk, mem := mx, os := os} : SymState).exitBlock
        V.regs.length V.stk.length = {regs := V.regs, stack := V.stk, mem := mx, os := os} := by
      simp [SymState.exitBlock, LkVars.bregs]
    rw [he]
    exact hnext _ ⟨rfl, rfl, rfl, hsk, hfr, witness⟩
  rw [bodyAnn, vcStmtGen_block_cons_mk]
  change vcStmtListGen _ _ _ _ _ _ _ _ (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  apply init_dc V
  dsimp only
  change vcStmtListGen _ _ _ _ _ _ _ _ (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  apply first_if hP hno hS V hd hstk hf st hm
  · rintro dc ⟨rs, stk, mx, osx⟩ hmid
    apply tail_vc hP hno hS V hd hmid hm hmd
    · exact hdone
    · exact hret
  · exact fun s hn => (hdone 0 s hn).1
  · exact hret

end Libpsl.Proof
