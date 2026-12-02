import SepLogic.Tactic

/-!
# Zero-Argument Call & `size_t` Normalization Macros (`Libpsl.Proof.Psl.Sep.CallMacros`)

Restores `c_call0` and `c_arg_norm` from `origin/dev:C99.Logic.Calls` without modifying
any framework file under `lean/framework/`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

set_option hygiene false in
/-- `c_call0 g pre`: call through the spec table a function that takes no arguments and
is handed no atoms (`f()`), after `c_fn_name`. -/
macro "c_call0" g:term:max pre:term:max : tactic =>
  `(tactic| (apply SafeN.call_pick $g (hd := rfl) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
             · rfl
             · rfl
             · exact Pick.nil
             · exact $pre
             · exact fun _ _ => trivial
             clear hS; intro rv _ _ hS))

/-- Put a goal about converted arguments into the form linear arithmetic can use: integer
kinds evaluated, and an `unsigned long` passed as `size_t` replaced by the value. -/
macro "c_arg_norm" : tactic =>
  `(tactic| ((try dsimp only [IntKind.signed, IntKind.bits, ofIntCast]);
             (try simp only [Bool.false_eq_true, ↓reduceIte, u64_arg'])))

/-- The same for a hypothesis. -/
macro "c_arg_norm" "at" h:ident : tactic =>
  `(tactic| ((try dsimp only [IntKind.signed, IntKind.bits, ofIntCast] at $h:ident);
             (try simp only [Bool.false_eq_true, ↓reduceIte, u64_arg'] at $h:ident)))

end C99.Logic
