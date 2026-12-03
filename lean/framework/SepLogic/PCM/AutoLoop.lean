import SepLogic.PCM.AutoPCM

/-!
# Loops with the Function's Own Frame (`SepLogic.PCM.AutoLoop`)

`WP.forCond_framed` and `WP.while_framed` prove one iteration for every frame: the invariant
owns what the loop touches, and what the rest of the function owns is hidden. An iteration that
leaves the function by `return` cannot be proved that way, since the function's postcondition
continuation is stated for the frame the function was entered with.

The rules here keep that frame: the invariant `I a` is over the whole assertion, and an
iteration is proved to wherever it goes (the loop header again, by the induction hypothesis it
is given; or the end of the function, by `return`).

- `WP.forCond_inv`: every way out of the loop is proved inside the iteration (also the exit when
  the condition is false).
- `WP.forCond_inv_exit`: the exit is proved once, from an assertion `Q b` the iterations hand
  over at `.stmt .nop`.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- `for (...; c; stp?) body` with an invariant `I` over the whole assertion and the frame `F`
fixed: an iteration is given the loop header as induction hypothesis and is proved to the end,
whether it comes back to the header, leaves the loop, or returns from the function. -/
theorem WP.forCond_inv {α : Type _} {N : Nat} (I : α → PProp)
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {env : Env} {blks : List BlockId}
    {m0 : Mem} {os0 : OSState} {k : Cont} {a0 : α} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hinit : PCMSt m0 (I a0) F)
    (hstep : ∀ (a : α) (m : Mem) (os : OSState), PCMSt m (I a) F →
      ∃ s', stepDet prog cfg
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s'))
    (hiter : ∀ (j : Nat), j ≤ N →
      (∀ a m os, PCMSt m (I a) F →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ) →
      ∀ a m os, PCMSt m (I a) F → ∀ s',
        stepDet prog cfg
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s') →
        WP prog cfg ext j s' Φ) :
    WP prog cfg ext N
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m0 os0 k) Φ := by
  have hAux : ∀ j, j ≤ N →
      ∀ a m os, PCMSt m (I a) F →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ := by
    intro j
    induction j with
    | zero =>
      intro _ a m os _
      exact ⟨Bool.false_ne_true, fun _ _ _ h => nomatch h⟩
    | succ j ih =>
      intro hle a m os hIa
      obtain ⟨s1, hd⟩ := hstep a m os hIa
      refine ⟨Bool.false_ne_true, (fun _ _ _ heq => by cases heq), ?_⟩
      intro s'' hsem
      have heq : s'' = s1 := step_det_unique hd hsem
      subst s''
      have hj : j ≤ N := Nat.le_of_succ_le hle
      exact hiter j hj (fun a' m' os' h' => ih hj a' m' os' h') a m os hIa s1 hd
  exact hAux N (Nat.le_refl N) a0 m0 os0 hinit

/-- `WP.forCond_inv` with the exit proved once: an iteration that leaves the loop hands over
`Q b` at `.stmt .nop`, and `hafter` goes on from there. -/
theorem WP.forCond_inv_exit {α β : Type _} {N : Nat}
    (I : α → PProp) (Q : β → PProp)
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {env : Env} {blks : List BlockId}
    {m0 : Mem} {os0 : OSState} {k : Cont}
    {a0 : α} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hinit : PCMSt m0 (I a0) F)
    (hstep : ∀ (a : α) (m : Mem) (os : OSState),
      PCMSt m (I a) F →
      ∃ s', stepDet prog cfg
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s'))
    (hiter : ∀ (j : Nat), j ≤ N →
      (∀ a m os, PCMSt m (I a) F →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ) →
      (∀ b m os, PCMSt m (Q b) F →
        WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ) →
      ∀ a m os, PCMSt m (I a) F → ∀ s',
        stepDet prog cfg
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) = some (.next s') →
        WP prog cfg ext j s' Φ)
    (hafter : ∀ b m os, PCMSt m (Q b) F →
      WP prog cfg ext N (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext N
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m0 os0 k) Φ := by
  have hexit : ∀ (j : Nat), j ≤ N → ∀ b m os, PCMSt m (Q b) F →
      WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ :=
    fun j hj b m os hsQ => (hafter b m os hsQ).le hj
  have hAux : ∀ j, j ≤ N →
      ∀ a m os, PCMSt m (I a) F →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) Φ := by
    intro j
    induction j with
    | zero =>
      intro _ a m os _
      exact ⟨Bool.false_ne_true, fun _ _ _ h => nomatch h⟩
    | succ j ih =>
      intro hle a m os hIa
      obtain ⟨s1, hd⟩ := hstep a m os hIa
      refine ⟨Bool.false_ne_true, (fun _ _ _ heq => by cases heq), ?_⟩
      intro s'' hsem
      have heq : s'' = s1 := step_det_unique hd hsem
      subst s''
      have hj : j ≤ N := Nat.le_of_succ_le hle
      exact hiter j hj (fun a' m' os' h' => ih hj a' m' os' h') (hexit j hj) a m os hIa s1 hd
  exact hAux N (Nat.le_refl N) a0 m0 os0 hinit

end

end SepLogic.PCM
