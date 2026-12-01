import Libpsl.Proof.LookupCalls

/-! Induction over the graph cursor and label offset of the lookup driver. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

private theorem measure_offset {L p o q u : Nat} (h : o < u) (hu : u ≤ L) :
    (L - u) * (L + 1) + (L - q) < (L - o) * (L + 1) + (L - p) := by
  have hmul := Nat.mul_le_mul_right (L + 1) (show L - u + 1 ≤ L - o by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Conditions on one pass through the outer body. Both fallthrough and continue restart the loop. -/
def BodyValid (prog : Prog) (specs : SpecEnv prog strictPointerConfig libcExt) (bt : BlockId)
    (baseEnv : Env) : Prop :=
  ∀ (V : LkVars) (m0 m : Mem) (os : OSState) (p o j n : Nat) (mb : Val) (k : ContPost),
    V.Distinct bt → V.Stacked m → Frame m0 m V.cells → V.State bt m p o j mb →
    (V.L - o) * (V.L + 1) + (V.L - p) < n →
    (∀ o2, o < o2 → o2 ≤ V.L → (V.L - o2) * (V.L + 1) + (V.L - o2) < n) →
    (∀ s, V.Next bt m0 os V.regs n s → k.onContinue s ∧ k.normal s) →
    (∀ r m', V.RetOK m0 m' → k.onReturn (.int .i32 r) m' os) →
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.regs, stack := V.stk, mem := m, os := os} (bodyAnn bt)

theorem outer_loop {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (hbody : BodyValid prog specs bt baseEnv)
    (V : LkVars) (hD : V.Distinct bt) {m3 : Mem} {os : OSState} (hstk : V.Stacked m3)
    (hst : V.State bt m3 0 0 0 .null) (k : ContPost)
    (hk_norm : ∀ s' : SymState, s'.regs = V.regs → s'.stack = V.stk → s'.os = os → V.Stacked s'.mem →
      Frame m3 s'.mem V.cells → k.normal s')
    (hk_ret : ∀ r m', V.RetOK m3 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.regs, stack := V.stk, mem := m3, os := os} (outerLoopAnn bt) := by
  rw [outerLoopAnn, vcStmtGen_whileLoop_mk]
  refine ⟨⟨rfl, rfl, rfl, rfl, V, 0, 0, 0, .null, rfl, rfl, hD, hstk, Frame.refl _ _, hst⟩, ?_⟩
  rintro n ⟨regs, stk, m, os'⟩ ⟨hr0, hs0, hos0, hn0, W, p, o, j, mb, hr, hs, hd, hs1, hf, hstate⟩
  dsimp only at hr0 hs0 hos0 hn0 hr hs hs1 hf hstate ⊢
  subst regs stk os' n
  have he : V = W := LkVars.eq_of_layout hr hs hst.2.1 hstate.2.1
  subst W
  apply gno_call hP hno hS V (hstate.gnoShape hd)
  intro rv m' hpost
  obtain ⟨hm, r, p', o', rfl, hoo, hpp, hstate'⟩ := hstate.after_gno hd hpost
  have hm' := hf.trans hm
  have hs' := hs1.of_frame hm
  rw [vcBranch_int]
  refine ⟨fun hn => ?_, fun _ => hk_norm _ rfl rfl rfl hs' hm'⟩
  have hmeas := LkVars.outer_measure (os := os) hstate
  have hp' := hpp hn
  obtain ⟨-, -, -, -, -, -, -, -, hpL, hoL, -⟩ := id hstate'
  apply hbody V m3 m' os p' o' j (outerMeas {regs := V.regs, stack := V.stk, mem := m, os := os}) mb _ hd hs' hm' hstate'
  · rw [hmeas]
    by_cases he : o = o'
    · subst he; omega
    · exact measure_offset (by omega) hoL
  · intro o2 hlt hle
    rw [hmeas]
    exact measure_offset (by omega) hle
  · intro s hnext
    obtain ⟨hr, hs, hos, st, fr, p2, o2, j2, mb2, state2, hlt⟩ := hnext
    have hinv : outerInv bt {regs := V.regs, stack := V.stk, mem := m3, os := os} (outerMeas s) s :=
      ⟨hr, hs, hos, rfl, V, p2, o2, j2, mb2, rfl, rfl, hd, st, fr, state2⟩
    obtain ⟨r2, s2, m2, os2⟩ := s
    dsimp only at hr hs hos st fr state2 hlt hinv ⊢
    subst r2 s2 os2
    have hm2 := LkVars.outer_measure (os := os) state2
    rw [← hm2] at hlt
    have hlt' := hlt
    exact ⟨⟨hlt', hinv⟩, ⟨hlt', hinv⟩⟩
  · exact hk_ret

end Libpsl.Proof
