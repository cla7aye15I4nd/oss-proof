import Libpsl.Proof.Psl.Sep.Specs

/-!
# Null-Domain Exits for `psl_unregistrable_domain` and `psl_registrable_domain`

When `domain == NULL`, both `psl_unregistrable_domain` and `psl_registrable_domain` return
`NULL` immediately without invoking any callee or reading any memory.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- Exact null-domain spec for `psl_unregistrable_domain` and `psl_registrable_domain`. -/
def domainNullSpec : FnSpec where
  paramTys := [pslP, strP]
  retTy := strP
  ghost := Val
  pre := fun pv args h => args = [pv, .null] ∧ Canon .ptr pv ∧ sepList [] h
  post := fun _ _ rv h => rv = .null ∧ sepList [] h

theorem psl_unregistrable_domain_null_body {prog : Prog} {ext : ExtHandler} {G : PMem} (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_unregistrable_domain"
      pslTU_fn_psl_unregistrable_domain domainNullSpec := by
  c_intro
  obtain ⟨rfl, hcan, hl⟩ := hpre
  cases g <;> simp [Canon] at hcan <;>
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨rfl, hl⟩)

theorem psl_registrable_domain_null_body {prog : Prog} {ext : ExtHandler} {G : PMem} (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_registrable_domain"
      pslTU_fn_psl_registrable_domain domainNullSpec := by
  c_intro
  obtain ⟨rfl, hcan, hl⟩ := hpre
  cases g <;> simp [Canon] at hcan <;>
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨rfl, hl⟩)

end Libpsl.PslSafety
