import C99.Logic.Tactic

/-! Assemble a body's direct callee contracts at its current step index. A supplier can
be an individual function proof or a verified table for the same program and frame. -/

namespace C99.Logic

open C99 C99.Sem

variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem} {n : Nat}

/-- Evidence for every requested (symbol, spec) pair, including repeated symbols. -/
def ImportsValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem) (n : Nat) :
    List (String × FnSpec) → Prop
  | [] => True
  | (f, S) :: rest => FnValid prog cfg ext G n f S ∧ ImportsValid prog cfg ext G n rest

theorem TableValid.ofImports {imports : List (String × FnSpec)}
    (h : ImportsValid prog cfg ext G n imports) :
    TableValid prog cfg ext G (SpecTable.ofList imports) n := by
  intro f S hf
  change imports.lookup f = some S at hf
  induction imports with
  | nil => cases hf
  | cons p rest ih =>
    obtain ⟨name, spec⟩ := p
    simp only [List.lookup] at hf
    split at hf
    · rename_i heq
      have : f = name := by simpa using heq
      cases this
      cases hf
      exact h.1
    · exact ih h.2 hf

/-- Export a body after its callees have supplied the contracts it uses. For recursive
groups, assemble entries together with `table_valid_ofList`. -/
theorem FnValid.ofBody {f : String} {fn : FnDef} {S : FnSpec}
    (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
    (hb : ∀ i, BodyValid prog cfg ext G i f fn S) (i : Nat) :
    FnValid prog cfg ext G i f S := by
  cases i with
  | zero => exact FnValid.zero f S
  | succ j => exact fnValid_succ_of_body hfn hok (fun k _ => hb k)

/-- Build a finite callee table. Each supplied term is valid at the current index.
Table lookups must compute to the exact contract at the call site. -/
macro "c_imports" "[" ps:term,* "]" : tactic => do
  let mut supply ← `(tactic| fail "no supplier for this function and contract")
  for p in ps.getElems.reverse do
    supply ← `(tactic| first | exact $p | exact ($p) _ _ rfl | $supply:tactic)
  `(tactic| (apply TableValid.ofImports
             repeat' apply And.intro
             all_goals first | exact True.intro | $supply:tactic))

/-- Verify a scalar-parameter leaf with empty owned heap. The pattern opens the
argument clause of its precondition. The optional term proves its postcondition on
each return path. -/
syntax "c_leaf" rcasesPat (" returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_leaf $args:rcasesPat) => `(tactic| c_leaf $args returning (fun _ hl => hl))
  | `(tactic| c_leaf $args:rcasesPat returning $post:term) =>
    `(tactic| (c_intro
               obtain ⟨$args:rcasesPat, hl⟩ := hpre
               refine body_enter (atoms0 := []) rfl rfl (by
                 repeat' apply And.intro
                 all_goals first | exact True.intro | exact ⟨_, rfl⟩) hco hH hl ?_
               intro m1 hS
               c_run
               all_goals c_exit $post))

end C99.Logic
