import C99.Logic.Tactic

/-!
# More Call Forms (`C99.Logic.Calls`)

`c_call0`: a call without arguments. The call step is then taken from the function
designator itself, not from the last argument, so `c_call` (which names the step
`stepDet_callArg_last`) does not apply.

`u64_arg`, `c_arg_norm`: what a `size_t` argument looks like after parameter passing.
-/

namespace C99.Logic

open C99 C99.Sem C99.Proof

set_option hygiene false in
/-- `c_call0 g pre`: call through the spec table a function that takes no arguments and
is handed no atoms (`f()`), after `c_fn_name`. `g` are the logical variables of the
callee's spec and `pre : ∀ h, sepList [] h → S.pre g [] h`. -/
macro "c_call0" g:term:max pre:term:max : tactic =>
  `(tactic| (apply SafeN.call_pick $g (hd := rfl) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
             · rfl
             · rfl
             · exact Pick.nil
             · exact $pre
             · exact fun _ _ => trivial
             clear hS; intro rv _ _ hS))

/-- An `unsigned long` value converted to `unsigned long` (an argument passed to a
`size_t` parameter) is the value itself. -/
theorem u64_arg (x : BitVec 64) :
    BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then x.toInt else (x.toNat : Int)) = x := by
  show BitVec.ofInt 64 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same for the form the executor leaves after normalising kinds. -/
theorem u64_arg' (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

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
