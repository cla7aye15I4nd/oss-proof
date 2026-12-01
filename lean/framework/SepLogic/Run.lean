import SepLogic.Tactic
import SepLogic.Struct

/-! A small extension around the base SafeN stepper for scalar local initialization. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

set_option hygiene false in
macro "c_val" : tactic =>
  `(tactic| ((try (conv =>
                    (arg 5; arg 1; arg 1; arg 1; arg 1;
                     dsimp only [c_kind, IntKind.signed, IntKind.bits, ofIntCast])));
             (try (conv =>
                    (arg 5; arg 1; arg 1; arg 1; arg 1;
                     simp only [Bool.false_eq_true, ↓reduceIte])));
             (try dsimp only [c_kind, IntKind.signed, IntKind.bits, ofIntCast] at hS);
             (try simp only [Bool.false_eq_true, ↓reduceIte] at hS)))

set_option hygiene false in
macro "c_decl_some" : tactic =>
  `(tactic| (apply SafeN.decl_some (hS := hS)
    <;> first | assumption | rfl
    <;> try (intro; simp [castVal])
    <;> try (intro m2 hS; clear hS; intro _ hS)))

set_option hygiene false in
syntax "c_safe_run" : tactic

set_option hygiene false in
syntax "c_safe_run_step" : tactic

set_option hygiene false in
macro "c_branch_int_step" : tactic =>
  `(tactic| (apply SafeN.branch_int <;> intro hc
    <;> (first | exact absurd hc (by decide) | (try c_norm at hc))
    <;> c_safe_run))

set_option hygiene false in
macro "c_log_or_step" : tactic =>
  `(tactic| (apply SafeN.log_or_int <;> intro _ <;> c_safe_run))

set_option hygiene false in
macro "c_log_and_step" : tactic =>
  `(tactic| (apply SafeN.log_and_int <;> intro _ <;> c_safe_run))

set_option hygiene false in
macro_rules
  | `(tactic| c_safe_run_step) => `(tactic| first
      | c_branch_int_step
      | c_log_or_step
      | c_log_and_step
      | c_decl_some
      | c_logic_step)

set_option hygiene false in
macro_rules
  | `(tactic| c_safe_run) => `(tactic| repeat c_safe_run_step)

set_option hygiene false in
/-- Update an owned scalar slot for a compound assignment with a defined operation and cast. -/
macro "c_safe_assign_op" : tactic =>
  `(tactic| (apply SafeN.assign_op (hS := hS); rfl; c_nth; rfl; rfl; rfl; rfl; rfl; clear hS; intro _ hS))

/-- Select every atom of a loop invariant from the current symbolic heap. -/
macro "c_safe_pick_all" : tactic =>
  `(tactic| repeat (first | exact Pick.nil | (apply Pick.cons; c_nth)))

set_option hygiene false in
/-- Introduce the invariant at a source for- or while-condition. -/
macro "c_safe_loop" inv:term:max init:term:max : tactic =>
  `(tactic| (
    first | apply SafeN.whileCond_of_forCond | skip
    refine SafeN.loop_head_inv $inv (fun _ _ => rfl) ?_ $init _ _ hS
    clear hS
    intro _ hle ih a _ _ hS
    replace hk := fun rv m' os' h' hq hH' => SafeN.le hle (hk rv m' os' h' hq hH')
    try replace hΓ := TableValid.le hle hΓ))

set_option hygiene false in
/-- Finish a back edge with the symbolic heap for the next iteration. -/
macro "c_safe_continue" next:term:max : tactic =>
  `(tactic| exact ih $next _ _ (St.pick_all hS (by c_safe_pick_all)))

end C99.Logic
