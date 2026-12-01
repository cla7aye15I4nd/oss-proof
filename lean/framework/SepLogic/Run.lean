import SepLogic.Tactic
import SepLogic.Struct

/-! A small extension around the base SafeN stepper for scalar local initialization. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

theorem toInt_bmod32 (e : BitVec 32) : e.toInt.bmod 4294967296 = e.toInt := by
  have h : (BitVec.ofInt 32 e.toInt).toInt = e.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
  rw [BitVec.ofInt_toInt] at h
  exact h.symm

theorem toInt_range32 (e : BitVec 32) : -2147483648 ≤ e.toInt ∧ e.toInt ≤ 2147483647 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

theorem ite_bit_toNat_eq_zero {c : Prop} [Decidable c] :
    ((if c then 1#32 else 0#32).toNat = 0) ↔ ¬c := by
  by_cases h : c <;> simp [h]

theorem ite_bit_toNat_ne_zero {c : Prop} [Decidable c] :
    ((if c then 1#32 else 0#32).toNat ≠ 0) ↔ c := by
  by_cases h : c <;> simp [h]

theorem ite_bit'_toNat_eq_zero {c : Prop} [Decidable c] :
    ((if c then 0#32 else 1#32).toNat = 0) ↔ c := by
  by_cases h : c <;> simp [h]

theorem ite_bit'_toNat_ne_zero {c : Prop} [Decidable c] :
    ((if c then 0#32 else 1#32).toNat ≠ 0) ↔ ¬c := by
  by_cases h : c <;> simp [h]

theorem bmod_256 (x : Int) : x.bmod 256 = (x + 128) % 256 - 128 := by
  rw [Int.bmod_def]
  split <;> omega

theorem bmod_65536 (x : Int) : x.bmod 65536 = (x + 32768) % 65536 - 32768 := by
  rw [Int.bmod_def]
  split <;> omega

theorem bmod_4294967296 (x : Int) :
    x.bmod 4294967296 = (x + 2147483648) % 4294967296 - 2147483648 := by
  rw [Int.bmod_def]
  split <;> omega

set_option hygiene false in
macro "c_norm" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed,
    IntKind.bits, cmpOrd, ofIntCast, BitVec.ofInt_toInt, BitVec.toInt_ofInt,
    BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_bmod32,
    ite_bit_toNat_eq_zero, ite_bit_toNat_ne_zero, ite_bit'_toNat_eq_zero,
    ite_bit'_toNat_ne_zero] $[$loc]?)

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
      | (c_branch_int_step <;> c_val)
      | (c_log_or_step <;> c_val)
      | (c_log_and_step <;> c_val)
      | (c_decl_some <;> c_val)
      | (c_logic_step <;> c_val))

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

/-- `++x`, `x++`, `--x`, `x--` on a scalar object. `res` is the value of the expression:
the new value for the prefix forms, the old one for the postfix forms. -/
theorem SafeN.inc_dec {n : Nat} {b : BlockId} {ty lty nty : CTy} {kd : AllocKind}
    {op : IncDecOp} {old nv res : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some old)))
    (hlty : lty.unqual = ty.unqual) (hsk : scalarKind? ty = some sk) (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hop : applyBinary cfg prog.tags m .add old lty (.int .i32 (BitVec.ofInt 32 (incDecDelta op)))
      (.int .i32) = some (nv, nty))
    (hcan : Canon sk nv)
    (hres : (incDecIsPre op = true ∧ res = nv) ∨ (incDecIsPre op = false ∧ res = old))
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some nv))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  obtain ⟨m', hwr, hS', _⟩ := hS.slot_write (wty := lty) hi hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  have hrd : readVal prog.tags m b 0 lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact hS.slot_read hi
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  cases op <;> simp [incDecIsPre] at hres <;> subst hres <;>
    simp [hmods, hrd, incDecDelta] at hop ⊢ <;> simp [hop, hwr, Option.bind]

end C99.Logic
