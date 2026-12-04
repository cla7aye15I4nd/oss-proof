import Lean.Elab.Tactic
import SepLogic.Calls
import SepLogic.LibcSpecs
import SepLogic.CStr
import SepLogic.Arith
import SepLogic.Struct
import SepLogic.BitField
import SepLogic.Layout
import SepLogic.Lend

/-!
# The Symbolic Executor (`SepLogic.Tactic`)

`c_exec_step` (and scoped `c_step` under `open scoped SepLogic.Stepper`) advances a goal
`SafeN … n (state)` by one semantic step, choosing the rule from the shape of the state
and keeping the symbolic-state hypothesis `hS` up to date. `c_steps` repeats it. Whatever
it cannot decide is left as a goal for the user: a call (which needs a precondition), a
loop head (which needs an invariant), a value of unknown shape, or an arithmetic side
condition. This is ordinary untrusted tactic code; the kernel checks the proof terms.

`SepLogic.AutoWP` defines unscoped `c_step` and `c_run` for `WPTerm` goals; the `SafeN`
versions of those two names are therefore exposed as scoped syntax under
`open scoped SepLogic.Stepper` (and unscoped as `c_exec_step`, `c_steps`, `c_exec_run`).
The conservative small-step stepper `c_logic_step` / `c_logic_steps` is retained for
existing body proofs.

Conventions: the current symbolic state is the hypothesis named `hS`; the spec table
at the current index is `hΓ`; the persistent sub-frame fact is `hG`; the caller's
continuation is `hk`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! The executor finds atoms by unification (`c_nth`, `c_mod_at`). The atom predicates are
sealed from here on: while they unfold, a failed match of one kind of atom against another
is decided by unfolding both definitions and comparing their bodies, and that comparison
gets slower with every symbolic value the heap holds. -/
set_option allowUnsafeReducibility true in
attribute [irreducible] slot arr sobj

theorem PopSlots.nil {tags : TypeEnv} {atoms : List HProp} : PopSlots tags [] atoms atoms := rfl

theorem PopSlots.cons {tags : TypeEnv} {b : BlockId} {bs : List BlockId} {ty : CTy}
    {v : Option Val} {atoms atoms' : List HProp} {i : Nat}
    (hi : nth? atoms i = some (slot tags .stack b ty v))
    (h : PopSlots tags bs (removeAt atoms i) atoms') :
    PopSlots tags (b :: bs) atoms atoms' :=
  ⟨i, _, hi, isBlock_slot, h⟩

open Lean Elab Tactic Meta in
/-- Find an atom at any position in the known portion of the symbolic heap. -/
elab "c_nth_find" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let_expr Eq _ lhs rhs := target | throwError "expected a lookup equality"
  unless lhs.isAppOfArity ``nth? 3 do throwError "expected an atom lookup"
  let args := lhs.getAppArgs
  let index := args[2]!
  let mut spine := args[1]!
  let mut i := 0
  repeat
    let xs ← whnf spine
    let cons := xs.isAppOfArity ``List.cons 3
    unless cons || xs.isAppOfArity ``List.nil 1 do break
    let value ← if cons then mkAppM ``some #[xs.getAppArgs[1]!] else
      pure (mkApp (mkConst ``Option.none [.zero]) args[0]!)
    if ← withoutModifyingState (isDefEq value rhs) then
      let saved ← saveState
      try
        if ← isDefEq index (mkNatLit i) then
          goal.refl
          replaceMainGoal []
          return
      catch _ => pure ()
      saved.restore
    unless cons do break
    spine := xs.getAppArgs[2]!
    i := i + 1
  throwError "atom lookup did not match the symbolic heap"

/-- Find the position of an atom in the symbolic heap. -/
macro "c_nth" : tactic => `(tactic| first
  | (show nth? _ 0 = _; exact rfl) | (show nth? _ 1 = _; exact rfl)
  | (show nth? _ 2 = _; exact rfl) | (show nth? _ 3 = _; exact rfl)
  | (show nth? _ 4 = _; exact rfl) | (show nth? _ 5 = _; exact rfl)
  | (show nth? _ 6 = _; exact rfl) | (show nth? _ 7 = _; exact rfl)
  | (show nth? _ 8 = _; exact rfl) | (show nth? _ 9 = _; exact rfl)
  | (show nth? _ 10 = _; exact rfl) | (show nth? _ 11 = _; exact rfl)
  | (show nth? _ 12 = _; exact rfl) | (show nth? _ 13 = _; exact rfl)
  | (show nth? _ 14 = _; exact rfl) | (show nth? _ 15 = _; exact rfl)
  | assumption
  | c_nth_find)

/-- Pop the stack slots of a scope off the symbolic heap. -/
macro "c_pop" : tactic =>
  `(tactic| · repeat (first
              | exact PopSlots.nil
              | (apply PopSlots.cons; c_nth)
              | (apply PopSlots.cons_arr; c_nth)
              | (apply PopSlots.cons_sobj; c_nth)))

/-- Resolve a name in the environment: peel locals and parameters off until a
hypothesis about the global environment applies. Works for "bound to this block" and
for "not bound". -/
macro "c_lookup" : tactic =>
  `(tactic| · repeat (first
    | assumption
    | rfl
    | (apply lookup_cons_eq; rfl)
    | (apply lookup_paramEnv_eq; rfl)))

open Lean Elab Tactic Meta in
/-- For every `(a &&& b).toNat` and `(a &&& b).toInt` in the goal whose mask `b` is a
closed term, add the fact that it is at most the mask (and, for `toInt`, non-negative).
The fact is stated about the very subterm of the goal, so that `omega` recognises it
whatever implicit arguments that subterm carries. The value of the mask is computed by
evaluation only to state the fact; its proof is checked by the kernel. -/
elab "c_and_bounds" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let ref ← IO.mkRef (#[] : Array Expr)
  g.forEach fun e => do
    if (e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2) && !e.hasLooseBVars then
      if e.getAppArgs[1]!.isAppOfArity ``HAnd.hAnd 6 then ref.modify (·.push e)
  for t in (← ref.get) do
    let e := t.getAppArgs[1]!
    let a := e.getAppArgs[4]!
    let b := e.getAppArgs[5]!
    if b.hasFVar || b.hasMVar then continue
    let n? ← try
        let tn ← mkAppM ``BitVec.toNat #[b]
        let n ← unsafe evalExpr Nat (mkConst ``Nat) tn
        pure (some n)
      catch _ => pure none
    let some n := n? | continue
    let tS ← Term.exprToSyntax t
    let aS ← Term.exprToSyntax a
    let bS ← Term.exprToSyntax b
    if t.isAppOf ``BitVec.toNat then
      try
        evalTactic (← `(tactic|
          have : $tS ≤ $(quote n) := C99.Logic.and_toNat_le $aS $bS (by decide)))
      catch _ => pure ()
    else
      try
        evalTactic (← `(tactic|
          have : 0 ≤ $tS ∧ $tS ≤ $(quote n) :=
            C99.Logic.and_toInt_bounds $aS $bS rfl (by decide) (by decide)))
      catch _ => pure ()

/-- A side condition of a rule: linear arithmetic, if need be with the bounds of the
bit-and terms it mentions. -/
macro "c_side" : tactic => `(tactic| first | c_arith | (c_and_bounds; c_arith))

/-- The range condition of an arithmetic rule. The path conditions are rewritten into `%`
by a literal; in the goal, a value that was stored in an `int` and read back is replaced
by the value itself wherever linear arithmetic shows that it fits (innermost first); the
rest is linear arithmetic. -/
macro "c_range" : tactic => `(tactic| first
  | omega
  | ((try simp only [bmod_256, bmod_65536, bmod_4294967296, bmod_18446744073709551616] at *);
     (try simp only [IntKind.bits, BitVec.ofInt_toInt]);
     (try simp (disch := omega) only [ofInt32_toInt_of_range]);
     omega))

/-- One recorded modification is of a block atom other than the one being accessed. -/
macro "c_mod_at" : tactic => `(tactic| first
    | exact ⟨0, _, by decide, rfl, isBlock_slot⟩ | exact ⟨0, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨0, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨1, _, by decide, rfl, isBlock_slot⟩ | exact ⟨1, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨1, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨2, _, by decide, rfl, isBlock_slot⟩ | exact ⟨2, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨2, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨3, _, by decide, rfl, isBlock_slot⟩ | exact ⟨3, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨3, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨4, _, by decide, rfl, isBlock_slot⟩ | exact ⟨4, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨4, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨5, _, by decide, rfl, isBlock_slot⟩ | exact ⟨5, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨5, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨6, _, by decide, rfl, isBlock_slot⟩ | exact ⟨6, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨6, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨7, _, by decide, rfl, isBlock_slot⟩ | exact ⟨7, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨7, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨8, _, by decide, rfl, isBlock_slot⟩ | exact ⟨8, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨8, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨9, _, by decide, rfl, isBlock_slot⟩ | exact ⟨9, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨9, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨10, _, by decide, rfl, isBlock_slot⟩ | exact ⟨10, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨10, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨11, _, by decide, rfl, isBlock_slot⟩ | exact ⟨11, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨11, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨12, _, by decide, rfl, isBlock_slot⟩ | exact ⟨12, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨12, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨13, _, by decide, rfl, isBlock_slot⟩ | exact ⟨13, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨13, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨14, _, by decide, rfl, isBlock_slot⟩ | exact ⟨14, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨14, _, by decide, rfl, isBlock_sobj⟩
    | exact ⟨15, _, by decide, rfl, isBlock_slot⟩ | exact ⟨15, _, by decide, rfl, isBlock_arr⟩
    | exact ⟨15, _, by decide, rfl, isBlock_sobj⟩)

/-- One recorded modification is of a block atom. -/
macro "c_mod_owned" : tactic => `(tactic| first
    | exact ⟨0, _, rfl, isBlock_slot⟩ | exact ⟨0, _, rfl, isBlock_arr⟩ | exact ⟨0, _, rfl, isBlock_sobj⟩
    | exact ⟨1, _, rfl, isBlock_slot⟩ | exact ⟨1, _, rfl, isBlock_arr⟩ | exact ⟨1, _, rfl, isBlock_sobj⟩
    | exact ⟨2, _, rfl, isBlock_slot⟩ | exact ⟨2, _, rfl, isBlock_arr⟩ | exact ⟨2, _, rfl, isBlock_sobj⟩
    | exact ⟨3, _, rfl, isBlock_slot⟩ | exact ⟨3, _, rfl, isBlock_arr⟩ | exact ⟨3, _, rfl, isBlock_sobj⟩
    | exact ⟨4, _, rfl, isBlock_slot⟩ | exact ⟨4, _, rfl, isBlock_arr⟩ | exact ⟨4, _, rfl, isBlock_sobj⟩
    | exact ⟨5, _, rfl, isBlock_slot⟩ | exact ⟨5, _, rfl, isBlock_arr⟩ | exact ⟨5, _, rfl, isBlock_sobj⟩
    | exact ⟨6, _, rfl, isBlock_slot⟩ | exact ⟨6, _, rfl, isBlock_arr⟩ | exact ⟨6, _, rfl, isBlock_sobj⟩
    | exact ⟨7, _, rfl, isBlock_slot⟩ | exact ⟨7, _, rfl, isBlock_arr⟩ | exact ⟨7, _, rfl, isBlock_sobj⟩
    | exact ⟨8, _, rfl, isBlock_slot⟩ | exact ⟨8, _, rfl, isBlock_arr⟩ | exact ⟨8, _, rfl, isBlock_sobj⟩
    | exact ⟨9, _, rfl, isBlock_slot⟩ | exact ⟨9, _, rfl, isBlock_arr⟩ | exact ⟨9, _, rfl, isBlock_sobj⟩
    | exact ⟨10, _, rfl, isBlock_slot⟩ | exact ⟨10, _, rfl, isBlock_arr⟩ | exact ⟨10, _, rfl, isBlock_sobj⟩
    | exact ⟨11, _, rfl, isBlock_slot⟩ | exact ⟨11, _, rfl, isBlock_arr⟩ | exact ⟨11, _, rfl, isBlock_sobj⟩
    | exact ⟨12, _, rfl, isBlock_slot⟩ | exact ⟨12, _, rfl, isBlock_arr⟩ | exact ⟨12, _, rfl, isBlock_sobj⟩
    | exact ⟨13, _, rfl, isBlock_slot⟩ | exact ⟨13, _, rfl, isBlock_arr⟩ | exact ⟨13, _, rfl, isBlock_sobj⟩
    | exact ⟨14, _, rfl, isBlock_slot⟩ | exact ⟨14, _, rfl, isBlock_arr⟩ | exact ⟨14, _, rfl, isBlock_sobj⟩
    | exact ⟨15, _, rfl, isBlock_slot⟩ | exact ⟨15, _, rfl, isBlock_arr⟩ | exact ⟨15, _, rfl, isBlock_sobj⟩)

set_option hygiene false in
/-- The access to a scalar object does not conflict with what the expression has
modified so far: nothing was modified, or only other atoms were. -/
macro "c_nomods" : tactic => `(tactic| first
  | rfl
  | (refine St.no_conflict hS (A := slot _ _ _ _ _) (by c_nth) isBlock_slot ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_at))))

set_option hygiene false in
/-- The same for a read of a buffer of the frame. -/
macro "c_nomods_frame" : tactic => `(tactic| first
  | rfl
  | (refine FArr.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned)))
  | (refine CStr.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
/-- The same for a write to an element of an owned array: nothing was modified, or only
other atoms were (`out[n++] = v`). -/
macro "c_nomods_arr" : tactic => `(tactic| first
  | rfl
  | (refine St.no_conflict hS (A := arr _ _ _ _ _ _) (by c_nth) isBlock_arr ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_at))))

/-- The size of a scalar or bit-field type, as a number. -/
macro "c_size_eq" : tactic => `(tactic| first
  | exact sizeofTy_scalar _ rfl
  | exact sizeofTy_bitField _ rfl
  | rfl)

/-- One of two byte ranges ends before the other starts. -/
macro "c_ranges" : tactic => `(tactic| first
  | exact .inl (Nat.le_of_ble_eq_true rfl)
  | exact .inr (Nat.le_of_ble_eq_true rfl))

set_option hygiene false in
/-- The access to a member of an owned object does not conflict with what the expression
has modified so far: nothing was modified, or only other atoms and other members of the
same object were. -/
macro "c_nomods_obj" : tactic => `(tactic| first
  | rfl
  | (apply St.no_conflict_cells (hS := hS) (hA := isBlock_sobj)
     · c_nth
     · c_size_eq
     · repeat (first
         | exact trivial
         | (refine ⟨?_, ?_⟩
            first
              | exact .inl (by c_mod_at)
              | exact .inr ⟨_, _, rfl, by c_size_eq, by decide, by decide, by c_ranges⟩))))

set_option hygiene false in
/-- The same for a read of an object of the frame. -/
macro "c_nomods_fobj" : tactic => `(tactic| first
  | rfl
  | (refine FObj.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

/-- The content of a member: computed from the value map, or a hypothesis. -/
macro "c_fld" : tactic => `(tactic| first | rfl | assumption)

set_option hygiene false in
/-- Read the place of a member: a scalar cell or a bit-field, of an owned object or of an
object of the frame. -/
macro "c_cell_read_place" : tactic => `(tactic| first
  | exact readPlace_array (by rfl)
  | exact ObjIn.readPlace (St.sobj_in hS (by c_nth)) (by rfl) (by rfl) (by c_fld) (by c_nomods_obj)
  | exact ObjIn.readPlace (FObj.objIn (by assumption) hS) (by rfl) (by rfl) (by c_fld)
      (by c_nomods_fobj)
  | exact ObjIn.readPlace_bf (St.sobj_in hS (by c_nth)) (by with_reducible rfl) (by rfl) (by rfl)
      (by c_fld) (by decide) (by decide) (by rfl) (by c_nomods_obj)
  | exact ObjIn.readPlace_bf (FObj.objIn (by assumption) hS) (by with_reducible rfl) (by rfl)
      (by rfl) (by c_fld) (by decide) (by decide) (by rfl) (by c_nomods_fobj))

set_option hygiene false in
macro "c_cell_read" : tactic => `(tactic|
  first
  | exact readSelection_of_array_extent (by rfl) (by first | rfl | assumption)
  | (try (first | rw [readSelection_scalar_root (by rfl)] | rw [readSelection_of_scalar_extent (by rfl) (by first | rfl | assumption)]); c_cell_read_place))

open Lean Elab Tactic Meta in
/-- Close a goal `fieldLayout? tags sty f = some _` from a hypothesis `HasLayout tags sty0 L`
in scope whose struct is `sty` up to `typedef`s. -/
elab "c_field" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOf ``C99.Logic.HasLayout then
      let s ← saveState
      try
        let h ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| exact HasLayout.field' $h rfl rfl))
        return
      catch _ => s.restore
  throwError "c_field: no `HasLayout` hypothesis in scope gives this member"

open Lean Elab Tactic Meta in
/-- Declare a local struct: the rule `SafeN.decl_sobj` with the size and alignment taken
from a hypothesis `HasSize tags sty0 L` in scope. -/
elab "c_decl_struct" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOf ``C99.Logic.HasSize then
      let s ← saveState
      try
        let h ← Term.exprToSyntax decl.toExpr
        let hS := mkIdent `hS
        evalTactic (← `(tactic|
          (apply SafeN.decl_sobj (hS := $hS) (hsz := $h)
           · rfl
           · rfl
           · rfl
           · decide)))
        return
      catch _ => s.restore
  throwError "c_decl_struct: no `HasSize` hypothesis in scope fits this declaration"

open Lean Elab Tactic Meta in
/-- Rewrite the path condition `hc` just introduced into integer arithmetic, unless its
term is so large that nothing could be read off it anyway (a comparison on a value that
accumulated dozens of operations); normalising such a term is slow and can exhaust the
elaborator's recursion limit. -/
elab "c_norm_hc" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hc | return
  let ty ← instantiateMVars decl.type
  if ty.approxDepth ≤ 40 then
    try evalTactic (← `(tactic| c_norm at $(mkIdent `hc):ident)) catch _ => pure ()

/-- Extension point of `c_step_core`: the rules of files that import this one. A file adds
its rules with `macro_rules | `(tactic| c_step_ext) => `(tactic| first | … | …)`; every
such set is tried, the most recently declared first. They come right after the rules
that branch on a symbolic integer and before everything else: some of the built-in rules
are stated for an arbitrary state and test by `rfl` what it steps to, and on a state that
needs one of the extension rules (an operator in `long` whose result has a range
condition, say) that test can start evaluating the operator and not come back. An
extension rule must therefore fail fast on states it is not for: fix the shape of the
top frame in its conclusion, and order its side conditions cheapest first. -/
syntax "c_step_ext" : tactic

macro_rules
  | `(tactic| c_step_ext) => `(tactic| fail "c_step_ext: no extension rule applies")

set_option hygiene false in
/-- One step of symbolic execution. Each alternative first unifies a rule with the
goal and only then discharges the rule's side conditions, in order.

The rules that branch on a symbolic integer come first. The alternatives after them
include rules stated for an arbitrary state, which test by `rfl` what the state steps
to; on a state that is about to branch on a symbolic value (`a || b`, `a && b`) that
test would evaluate the condition, and for a comparison with a large constant the
evaluation does not come back (`Nat.sub x 16180` is unfolded 16180 times). -/
macro "c_step_core" : tactic => `(tactic| first
  | (apply SafeN.branch_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | (apply SafeN.loop_cond_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | (apply SafeN.do_cond_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | (apply SafeN.cond_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | (apply SafeN.log_or_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | (apply SafeN.log_and_int <;> intro hc <;> (first | exact absurd hc (by decide) | skip) <;> c_norm_hc)
  | c_step_ext
  | (apply SafeN.read_var (hS := hS); rfl; c_nth; rfl; c_nomods)
  | (apply SafeN.read_deref (hS := hS); rfl; c_nth; rfl; rfl; c_nomods)
  | (apply SafeN.enum_const; c_lookup; (first | rfl | assumption))
  | (apply SafeN.assign (hS := hS); c_nth; rfl; rfl; c_nomods; (first | exact castVal_int_self_eq rfl _ | rfl); clear hS; intro _ hS)
  | (apply SafeN.u64_sub_assign (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; c_nomods; rfl; omega; clear hS; intro _ hS)
  | (apply SafeN.i64_mod_assign_u32 (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; c_nomods; rfl; omega;
     clear hS; intro _ hS)
  | (apply SafeN.assign_op (hS := hS); rfl; c_nth; rfl; rfl; c_nomods; rfl; rfl; clear hS; intro _ hS)
  | (apply SafeN.decl_none (hS := hS); rfl; rfl; clear hS; intro _ hS)
  | (apply SafeN.decl_arr (hS := hS); rfl; rfl; rfl; decide; clear hS; intro _ hS)
  | (apply SafeN.decl_some (hd := stepDet_varInit ..) (hS := hS); rfl;
     (intro _; (first | exact castVal_int_self_eq rfl _ | rfl));
     clear hS; intro _ hS)
  | (apply SafeN.block_end (hS := hS); c_pop; clear hS; intro _ hS)
  | (apply SafeN.break_stmt (hS := hS); rfl; c_pop; clear hS; intro _ hS)
  | (apply SafeN.return_val (hS := hS); rfl; rfl; (first | exact castVal_int_self_eq rfl _ | rfl); c_pop; clear hS; intro _ hS)
  | (apply SafeN.return_void (hS := hS); rfl; rfl; c_pop; clear hS; intro _ hS)
  | (apply SafeN.fall_off (hS := hS); c_pop; clear hS; intro _ hS)
  | (apply SafeN.str_lit (hS := hS); decide; clear hS; intro _ _ hS)
  | (apply SafeN.continue_stmt (hS := hS); rfl; c_pop; clear hS; intro _ hS)
  | (apply SafeN.arr_index_lval (hS := hS); c_nth; rfl; rfl; rfl; (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_side; c_side)
  | (apply SafeN.arr_assign (hS := hS); c_nth; rfl; rfl; rfl; c_nomods_arr; c_side; c_side; rfl; (first | exact castVal_int_self_eq rfl _ | rfl);
     clear hS; intro _ hS)
  | (apply SafeN.arr_index_read (hS := hS); c_nth; rfl; rfl; rfl; (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); rfl; c_side; c_side; rfl; rfl)
  | (refine SafeN.arrow_read (by with_reducible rfl) (by rfl) (by c_field) (by c_cell_read) ?_ (by first | rfl | assumption))
  | (refine SafeN.arrow_lval (by with_reducible rfl) (by rfl) (by c_field) ?_ (by first | rfl | assumption) (by first | rfl | assumption))
  | (refine SafeN.member_lval0 (by with_reducible rfl) (by c_field) ?_ (by first | rfl | assumption))
  | (refine SafeN.member_lval (by with_reducible rfl) (by c_field) (by decide) ?_ (by first | rfl | assumption))
  | (apply SafeN.member_read0; (with_reducible rfl); c_field; c_cell_read)
  | (apply SafeN.member_read; (with_reducible rfl); c_field; decide; c_cell_read)
  | (apply SafeN.cell_deref; (with_reducible rfl); rfl; c_cell_read)
  | (apply SafeN.cell_assign (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; rfl; c_nomods_obj;
     (first | exact castVal_int_self_eq rfl _ | rfl); clear hS; intro _ hS)
  | (apply SafeN.cell_assign_op (hS := hS); (with_reducible rfl); rfl; c_nth; rfl; rfl; rfl; c_fld; c_nomods_obj; rfl;
     (first | exact castVal_int_self_eq rfl _ | rfl); clear hS; intro _ hS)
  | (apply SafeN.cell_u32_inc_dec (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; rfl; rfl; c_fld;
     c_nomods_obj; (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)); rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.cell_u64_inc_dec (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; rfl; rfl; c_fld;
     c_nomods_obj; (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)); rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.cell_inc_dec (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; rfl; rfl; c_fld;
     c_nomods_obj; rfl; rfl; (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     clear hS; intro _ hS)
  | (apply SafeN.bf_assign (hS := hS); (with_reducible rfl); (with_reducible rfl); c_nth; rfl; rfl;
     c_fld; decide; decide; c_nomods_obj; rfl; rfl; rfl; clear hS; intro _ hS)
  | (c_decl_struct; clear hS; intro _ hS)
  | (apply SafeN.u32_inc_dec (hS := hS); c_nth; rfl; rfl; rfl; c_nomods;
     (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)); rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.u64_inc_dec (hS := hS); c_nth; rfl; rfl; rfl; c_nomods;
     (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)); rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.i32_inc_dec (hS := hS); c_nth; rfl; rfl; rfl; c_nomods;
     (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)); rfl; c_side;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.inc_dec (hS := hS); c_nth; rfl; rfl; rfl; c_nomods; rfl; rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); clear hS; intro _ hS)
  | (apply SafeN.switch_conc; rfl)
  | (apply SafeN.switch_int; intro iv hiv; (try c_norm at hiv))
  | (apply SafeN.bptr_inc_dec (hS := hS); c_nth; assumption; exact ⟨rfl, rfl⟩; rfl; rfl; exact ⟨rfl, rfl⟩; rfl; c_nomods;
     (first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _));
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     c_side; c_side; c_side; c_side; clear hS; intro _ hS)
  | (apply SafeN.bptr_add_assign (hS := hS); c_nth; assumption; exact ⟨rfl, rfl⟩; rfl; exact ⟨rfl, rfl⟩; rfl; c_nomods;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     c_side; c_side; c_side; c_side; clear hS; intro _ hS)
  | (apply SafeN.cstr_deref (hS := hS); assumption; rfl; exact ⟨rfl, rfl⟩; c_nomods_frame;
     c_side; c_side; intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
     have hxb : x.toNat < 256 := x.isLt;
     have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
  | (apply SafeN.cstr_index (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; exact ⟨rfl, rfl⟩;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_nomods_frame;
     c_side; c_side; c_side; c_side; intro (x : BitVec 8) (hx0 : x.toNat = 0 ↔ _);
     (try simp (disch := omega) only [IntKind.bits, ofInt32_toInt_of_range] at hx0);
     have hxb : x.toNat < 256 := x.isLt;
     have hxz : x.toInt = 0 ↔ x.toNat = 0 := toInt_eq_zero_iff8 x)
  | (apply SafeN.bptr_deref (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; exact ⟨rfl, rfl⟩; c_nomods_frame;
     c_side; c_side; intro (x : BitVec 8); have hxb : x.toNat < 256 := x.isLt)
  | (apply SafeN.bptr_index (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; exact ⟨rfl, rfl⟩;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_nomods_frame;
     c_side; c_side; c_side; c_side; intro (x : BitVec 8); have hxb : x.toNat < 256 := x.isLt)
  | (apply SafeN.bptr_add (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; exact ⟨rfl, rfl⟩;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     c_side; c_side; c_side; c_side)
  | (apply SafeN.bptr_cmp (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; rfl;
     c_side; c_side; c_side; c_side)
  | (apply SafeN.bptr_diff (hS := hS); assumption; exact ⟨rfl, rfl⟩; rfl; rfl; exact ⟨rfl, rfl⟩;
     c_side; c_side; c_side; c_side)
  | (apply SafeN.var_array; c_lookup; rfl)
  | (apply SafeN.size_of; rfl)
  | (apply SafeN.of_det; rfl)
  | (apply SafeN.discard)
  | (apply SafeN.bin_lhs)
  | (apply SafeN.call_arg_next)
  | (apply SafeN.cast; (first | exact castVal_int_self_eq rfl _ | rfl))
  | (apply SafeN.binop; rfl)
  | (apply SafeN.shr_i32; (with_reducible rfl); rfl; rfl; (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     exact rfl; decide; c_side)
  | (apply SafeN.shl_i32; (with_reducible rfl); rfl; rfl; (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     exact rfl; decide; c_side;
     c_side)
  | (apply SafeN.binop (hop := applyBinary_i32_sub ?_))
  | (apply SafeN.binop (hop := applyBinary_i32_add ?_))
  | (apply SafeN.arith_i32; rfl; rfl; rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩);
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); exact rfl; c_range)
  | (apply SafeN.arith_i32 (hty := rfl) (hk1 := rfl) (hk2 := rfl)
       (hi1 := by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩)
       (hi2 := by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) (hop := rfl) (hr := ?_))
  | (apply SafeN.udivmod_u32; rfl; (first | exact .inl rfl | exact .inr rfl); c_side;
     intro (r : BitVec 32))
  | (apply SafeN.unop; rfl)
  | (apply SafeN.of_exprPure; rfl))

open Lean Elab Tactic Meta in
/-- Fail when the goal's state is a loop head (the condition of a `while` or `for`
loop is about to be evaluated), so that the executor stops there instead of unrolling
the loop. This only looks at head constructors; it is a cheap syntactic test, not a rule. -/
elab "c_fail_at_loop_head" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  if g.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let s ← whnf args[4]!
    if s.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf s.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.expr then
        let es ← whnf ctrl.getAppArgs[0]!
        let ctx ← whnf ctrl.getAppArgs[1]!
        if (ctx.isAppOf ``C99.Sem.ExprCtx.whileCond || ctx.isAppOf ``C99.Sem.ExprCtx.forCond)
            && es.isAppOf ``C99.Sem.ExprState.eval then
          let fs ← whnf es.getAppArgs[2]!
          if fs.isAppOf ``List.nil then
            if ← isDefEq es.getAppArgs[1]! ctx.getAppArgs[0]! then
              throwError "loop head: supply an invariant with `c_loop`"
      if ctrl.isAppOf ``C99.Sem.Control.stmt then
        let st ← whnf ctrl.getAppArgs[0]!
        if st.isAppOf ``C99.CStmt.doWhileStmt then
          throwError "`do` loop: enter it with `c_step_core`, then supply an invariant with `c_inv`"
        let k ← whnf s.getAppArgs[5]!
        if k.isAppOf ``C99.Sem.Cont.loop then
          let isDo ← whnf k.getAppArgs[3]!
          if isDo.isConstOf ``Bool.true then
            if ← withoutModifyingState (isDefEq st k.getAppArgs[2]!) then
              throwError "body of a `do` loop: supply an invariant with `c_inv`, or close with `c_continue`"
          else
            let c? ← whnf k.getAppArgs[0]!
            if c?.isAppOf ``Option.none then
              if ← withoutModifyingState (isDefEq st k.getAppArgs[2]!) then
                throwError "body of a `for (;;)` loop: supply an invariant with `c_inv`, or close with `c_continue`"

open Lean Elab Tactic Meta in
/-- Fail when a `c_join` is open (a hypothesis `hjoin` is in scope) and the goal's state
is its meeting point, so that the executor stops there instead of running on into the
code that `c_join` verifies separately. -/
elab "c_fail_at_join" : tactic => withMainContext do
  let lctx ← getLCtx
  let decls := [`hjoin, `hjoin0].filterMap lctx.findFromUserName?
  if decls.isEmpty then return
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  unless g.isAppOf ``C99.Logic.SafeN && args.size == 5 do return
  let s ← whnf args[4]!
  unless s.isAppOf ``C99.Sem.RunState.running do return
  let ctrl ← whnf s.getAppArgs[0]!
  unless ctrl.isAppOf ``C99.Sem.Control.stmt do return
  let st ← whnf ctrl.getAppArgs[0]!
  unless st.isAppOf ``C99.CStmt.nop do return
  for decl in decls do
    let hit ← withoutModifyingState do
      let (_, _, concl) ← forallMetaTelescopeReducing (← instantiateMVars decl.type)
      isDefEq concl g
    if hit then
      throwError "meeting point of a `c_join`: close this path with `c_joined` (`c_joined_outer` for the enclosing join)"

set_option hygiene false in
/-- Put the value just computed, and the values in the symbolic heap, into canonical
form: integer kinds evaluated, no leftover case analysis on signedness. Definitional
rewriting only, so nothing has to be proven and the kernel has nothing to re-check. -/
macro "c_val" : tactic =>
  `(tactic| ((try (conv =>
                    (arg 5; arg 1; arg 1; arg 1; arg 1;
                     dsimp only [c_kind, IntKind.signed, IntKind.bits, ofIntCast])));
             (try (conv =>
                    (arg 5; arg 1; arg 1; arg 1; arg 1;
                     simp only [Bool.false_eq_true, ↓reduceIte])));
             (try dsimp only [c_kind, IntKind.signed, IntKind.bits, ofIntCast] at hS);
             (try simp only [Bool.false_eq_true, ↓reduceIte] at hS)))

open Lean Elab Tactic Meta in
/-- Forget integer values of the symbolic heap whose term has grown large: each is
replaced by a fresh variable of the same type. A checksum that accumulates over a
hundred additions is such a value; nothing about it is ever needed, and carrying its
term makes every later step slower. Counters, sizes and offsets stay small and are
kept. The bound is on the nesting depth of the term. -/
elab "c_forget_big" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hS | return
  let ty ← instantiateMVars decl.type
  let ref ← IO.mkRef (#[] : Array Expr)
  ty.forEach' fun e => do
    if e.isAppOfArity ``Machine.Val.int 2 then
      let v := e.getAppArgs[1]!
      if v.approxDepth > 24 && !v.hasLooseBVars && !v.isFVar then ref.modify (·.push v)
      return false
    return true
  for v in (← ref.get) do
    try
      let vS ← Term.exprToSyntax v
      evalTactic (← `(tactic| generalize $vS = x at hS ⊢))
    catch _ => pure ()

open Lean Elab Tactic Meta in
/-- Put the atom list of `hS` into the form `[A₀, A₁, …]`. The rules state the new heap
as `replaceAt atoms i A`, `removeAt atoms i`, `A :: atoms`; left like that the list nests
one level deeper with every write, and finding an atom in it (`c_nth`, by unfolding)
takes time exponential in the depth — after a dozen assignments to members of one object,
seconds per step. Only the spine of the list is evaluated; the atoms are not touched. -/
elab "c_norm_atoms" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hS | return
  let ty ← instantiateMVars decl.type
  unless ty.isAppOfArity ``C99.Logic.St 3 do return
  let args := ty.getAppArgs
  let atoms := args[1]!
  let rec norm : Nat → Expr → MetaM (Option Expr)
    | 0, _ => pure none
    | fuel + 1, e => do
      let e' ← whnf e
      if e'.isAppOfArity ``List.nil 1 then return some e'
      if e'.isAppOfArity ``List.cons 3 then
        let a := e'.getAppArgs
        let some tl ← norm fuel a[2]! | return none
        return some (mkAppN e'.getAppFn #[a[0]!, a[1]!, tl])
      return none
  let some atoms' ← norm 64 atoms | return
  if atoms' == atoms then return
  let g ← getMainGoal
  let g' ← g.changeLocalDecl decl.fvarId (mkAppN ty.getAppFn #[args[0]!, atoms', args[2]!])
  replaceMainGoal [g']

/-- One step of symbolic execution; refuses to step past a loop head, which needs an
invariant (`c_loop`), and past the meeting point of an open `c_join`. -/
macro "c_exec_step" : tactic =>
  `(tactic| (c_fail_at_loop_head; c_fail_at_join;
             c_step_core <;> (c_val; c_forget_big; c_norm_atoms)))

/-- Run the symbolic executor until it needs help. -/
macro "c_steps" : tactic => `(tactic| repeat c_exec_step)

/-- Run the symbolic executor on every path: like `c_steps`, but it also continues in
the other goal after each branch. What is left are the states that need help and the
function's exits. -/
macro "c_exec_run" : tactic => `(tactic| repeat (any_goals c_exec_step))

open Lean Elab Tactic in
/-- `c_quiet tacs`: run `tacs` without recording elaboration information for them (the
data behind hovers and go-to-definition). The executor takes thousands of small steps on
large goals, and that record is what most of the memory of a long body proof goes to. -/
elab "c_quiet " t:tacticSeq : tactic => withEnableInfoTree false (evalTactic t)

set_option hygiene false in
/-- A name that denotes a function. The three linking facts about the name (not bound
in the environment, not an enumeration constant, its prototype) are taken from the
hypotheses in scope; `lemmas` are extra `simp` lemmas, typically the function
definition being verified. -/
macro "c_fn_name" "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply SafeN.fn_name
             · c_lookup
             · first | rfl | assumption | simp [enumConst?, $lemmas,*]
             · first | rfl | assumption))

set_option hygiene false in
/-- Call through the spec table when the precondition owns nothing: `c_call_emp g pre`
with `g` the logical variables of the callee's spec. -/
macro "c_call_emp" g:term:max pre:term:max : tactic =>
  `(tactic| (apply SafeN.call_emp $g (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS)
               (hG := hG)
             · rfl
             · rfl
             · exact $pre
             · exact fun _ _ => trivial
             clear hS; intro rv _ _ hS))

set_option hygiene false in
/-- Call through the spec table, passing the atom at position `i`: `c_call_atom i g pre`. -/
macro "c_call_atom" i:num g:term:max pre:term:max : tactic =>
  `(tactic| (apply SafeN.call_atom $g (i := $i) (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl)
               (hS := hS) (hG := hG)
             · rfl
             · rfl
             · rfl
             · exact $pre
             · exact fun _ _ => trivial
             clear hS; intro rv _ _ hS))

/-- The values the parameters receive: computed, or built one argument at a time when
an argument is a symbolic pointer (its `Canon .ptr` fact is taken from the context). -/
macro "c_coerce" : tactic =>
  `(tactic| first
    | rfl
    | (apply coerce_of
       repeat (first
         | exact CoerceArgs.nil
         | (apply CoerceArgs.cons
            first
              | rfl
              | (apply castVal_ptr_canon
                 · rfl
                 · assumption)))))

set_option hygiene false in
/-- `c_call_lend_arr g pre ro`: call through the spec table a function that owns nothing and
only reads, when what it reads is owned by the caller (a local array holding a string).
`pre : S.pre g args PMem.empty`, and `ro : ∀ h2 F', sepList atoms h2 → (∀ b blk, h2 b =
some blk → F' b = some blk) → PMem.Sub F F' → S.ro g args F'` establishes the read-only
part of the contract from the caller's atoms (`arr_cstr`) and frame. -/
macro "c_call_lend_arr" g:term:max pre:term:max ro:term:max : tactic =>
  `(tactic| (apply SafeN.call_lend_arr $g (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS)
               (hG := hG)
             · rfl
             · c_coerce
             · exact $pre
             · exact $ro
             clear hS; intro rv _ _ hS))

open Lean in
/-- `c_call [i, j, …] g pre ro`: call through the spec table, handing over the atoms at
positions `i, j, …` of the symbolic heap (as currently numbered, in the order the
callee's precondition lists them). `g` are the logical variables of the callee's spec,
`pre : ∀ h, sepList picked h → S.pre g args h`, and `ro : ∀ F', PMem.Sub F F' → S.ro g
args F'` establishes the read-only part from the caller's frame (omit it when the spec
has none). -/
syntax "c_call" "[" num,* "]" term:max term:max (colGt term:max)? : tactic

set_option hygiene false in
open Lean in
macro_rules
  | `(tactic| c_call [$idxs,*] $g $pre $[$ro]?) => do
    let is := idxs.getElems.map (·.getNat)
    let mut rel : Array Nat := #[]
    for k in [0:is.size] do
      let mut r := is[k]!
      for j in [0:k] do
        if is[j]! < is[k]! then r := r - 1
      rel := rel.push r
    let mut t ← `(Pick.nil)
    for r in rel.reverse do
      t ← `(Pick.cons (i := $(Syntax.mkNumLit (toString r))) rfl $t)
    let roT ← match ro with
      | some r => pure r
      | none => `((fun _ _ => trivial))
    `(tactic| (apply SafeN.call_pick $g (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS)
                 (hG := hG)
               · rfl
               · c_coerce
               · exact $t
               · exact $pre
               · exact $roT
               clear hS; intro rv _ _ hS))

open Lean in
/-- `c_call_lend [i, j, …] g pre ro`: as `c_call`, for a callee that only reads something
the caller owns. `ro : ∀ h2, sepList rest h2 → PMem.Sub F (PMem.union h2 F) → S.ro g args
(PMem.union h2 F)`, where `rest` are the atoms the caller keeps: an owned object among
them is lent with `FObj.of_owned hl (by c_nth) _`, and a fact about the caller's own
frame is carried over with `FObj.mono` (or `FArr.mono`, `CStr.mono`). -/
syntax "c_call_lend" "[" num,* "]" term:max term:max term:max : tactic

set_option hygiene false in
open Lean in
macro_rules
  | `(tactic| c_call_lend [$idxs,*] $g $pre $ro) => do
    let is := idxs.getElems.map (·.getNat)
    let mut rel : Array Nat := #[]
    for k in [0:is.size] do
      let mut r := is[k]!
      for j in [0:k] do
        if is[j]! < is[k]! then r := r - 1
      rel := rel.push r
    let mut t ← `(Pick.nil)
    for r in rel.reverse do
      t ← `(Pick.cons (i := $(Syntax.mkNumLit (toString r))) rfl $t)
    `(tactic| (apply SafeN.call_lend $g (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS)
                 (hG := hG)
               · rfl
               · c_coerce
               · exact $t
               · exact $pre
               · exact $ro
               clear hS; intro rv _ _ hS))

set_option hygiene false in
/-- After a call: open the callee's postcondition, which is the front atom. The pattern
destructures it and must name the heap part `hl : sepList [...] _`; those atoms are
spliced into the symbolic heap. -/
macro "c_open" pat:rcasesPat : tactic =>
  `(tactic| (obtain ⟨_, $pat, hre⟩ := hS.head_elim
             replace hS := St.flat_head (hre _ hl)
             clear hre hl
             simp only [List.cons_append, List.nil_append] at hS
             try dsimp only at *))

/-- Inside a `switch`: the scrutinee equals the label `c` (`h : iv = c`). -/
macro "c_case" h:term:max : tactic =>
  `(tactic| (apply SafeN.switch_case $h; exact rfl))

/-- Inside a `switch`: the scrutinee equals none of the labels; go to `default:`, or
past the statement when there is none. The facts `iv ≠ c` are taken from the context. -/
macro "c_default" : tactic =>
  `(tactic| first
    | (apply SafeN.switch_default
       · intro c hc
         simp [caseLabels, caseLabels.caseLabelsList] at hc
         omega
       · exact rfl)
    | (apply SafeN.switch_skip
       · intro c hc
         simp [caseLabels, caseLabels.caseLabelsList] at hc
         omega
       · exact rfl))

set_option hygiene false in
/-- At a loop head: `c_loop I a`, with `I : α → List HProp` the symbolic heap at the
head as a function of what changes between iterations, and `a` its current value.
Leaves the body obligation with the loop hypothesis `ih` and the logical variables `a`
in scope; the body proof ends with `exact ih a' _ _ hS` when it is back at the head.
When the condition is a plain variable (`for (; n; n--)`), the body obligation starts
after that variable has been read. -/
macro "c_loop" I:term:max a:term:max : tactic =>
  `(tactic| ((first | apply SafeN.whileCond_of_forCond | skip)
             first
               | refine SafeN.loop_head_inv $I (fun _ _ => rfl) ?_ $a _ _ hS
               | refine SafeN.loop_head_var_inv $I (by rfl) (fun _ => by c_nth) rfl ?_ $a _ _ hS
             clear hS
             intro _ hle ih a _ _ hS
             replace hk := fun rv m' os' h' hq hH' => SafeN.le hle (hk rv m' os' h' hq hH')
             try replace hΓ := TableValid.le hle hΓ
             try replace hjoin := fun a' m' os' h' => SafeN.le hle (hjoin a' m' os' h')
             try replace hjoin0 := fun a' m' os' h' => SafeN.le hle (hjoin0 a' m' os' h')
             try replace ih0 := fun a' m' os' h' => SafeN.le hle (ih0 a' m' os' h')))

open Lean Elab Tactic Meta in
/-- Fail when the goal's state is about to execute an `if` statement. -/
elab "c_fail_at_if" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  if g.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let s ← whnf args[4]!
    if s.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf s.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.stmt then
        let st ← whnf ctrl.getAppArgs[0]!
        if st.isAppOf ``C99.CStmt.ifStmt then
          throwError "at an `if` statement"

/-- Run the symbolic executor up to the next `if` statement (a place to `c_join`). -/
macro "c_to_if" : tactic => `(tactic| repeat (c_fail_at_if; c_exec_step))

open Lean Elab Tactic Meta in
/-- Fail when the goal's state is about to execute a `for`, `while` or `do` statement. -/
elab "c_fail_at_loop_stmt" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  if g.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let s ← whnf args[4]!
    if s.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf s.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.stmt then
        let st ← whnf ctrl.getAppArgs[0]!
        if st.isAppOf ``C99.CStmt.forStmt || st.isAppOf ``C99.CStmt.whileStmt
            || st.isAppOf ``C99.CStmt.doWhileStmt then
          throwError "at a loop statement"

/-- Run the symbolic executor up to the next loop statement, before its initialiser
(a place to `c_join` when the loop is left both by its condition and by `break`). -/
macro "c_to_loop" : tactic => `(tactic| repeat (c_fail_at_loop_stmt; c_exec_step))

set_option hygiene false in
/-- `c_join Q a0` at a statement after which several paths meet: `Q : α → List HProp`
is the symbolic heap at the meeting point, listed in the current order, and `a0` the
values for which it is the current heap. Leaves two goals: the rest of the function
from `Q` (with `a` and `hS` in scope), then the statement itself with `hjoin` in scope;
a path that reaches the meeting point is closed by `c_joined a`. -/
macro "c_join" Q:term:max a0:term:max : tactic =>
  `(tactic| refine SafeN.join_from $Q $a0 hS (fun a _ _ hS => ?_) (fun hjoin => ?_))

set_option hygiene false in
/-- `c_join_via R c0 f`: as `c_join`, when the symbolic heap at the meeting point has a
different shape from the current one. `R : γ → List HProp` is a family of heaps, listed in
the current order, with the current heap `R c0`; the heap at the meeting point is
`R (f a)`. Typically `γ` is the content of the slots that change shape (as `Option Val`)
and `f` says what they hold afterwards: a variable that a `for` loop initialises and that
is read after the loop is `none` (or unknown) before and `some (.int .i32 a.j)` after. -/
macro "c_join_via" R:term:max c0:term:max f:term:max : tactic =>
  `(tactic| refine SafeN.join_from_via $R $c0 $f hS (fun a _ _ hS => ?_) (fun hjoin => ?_))

/-- Match a list of atoms against the symbolic heap, in any order. -/
macro "c_pick_all" : tactic =>
  `(tactic| repeat (first | exact Pick.nil | (apply Pick.cons; c_nth)))

set_option hygiene false in
/-- Close a path that has reached the meeting point of a `c_join`. -/
macro "c_joined" a:term:max : tactic =>
  `(tactic| exact hjoin $a _ _ (St.pick_all hS (by c_pick_all)))

set_option hygiene false in
/-- Close a path that has reached the meeting point of the enclosing `c_join` from inside
a nested one (a `break` out of a loop from inside an `if` that is itself joined). Before
the nested `c_join`, save the enclosing join with `have hjoin0 := hjoin`; `c_steps` then
stops at both meeting points, and `c_loop` / `c_inv` keep `hjoin0` usable. -/
macro "c_joined_outer" a:term:max : tactic =>
  `(tactic| exact hjoin0 $a _ _ (St.pick_all hS (by c_pick_all)))

set_option hygiene false in
/-- Back at the loop head (after the body, or at a `continue`): `c_continue a'` with the
new values of the loop's logical variables. The atoms of the invariant are found in the
symbolic heap whatever their current order. -/
macro "c_continue" a:term:max : tactic =>
  `(tactic| exact ih $a _ _ (St.pick_all hS (by c_pick_all)))

set_option hygiene false in
/-- An invariant at the current state, a statement that the execution reaches again (the
body of a `do`-`while`, entered with `c_step_core`, or of a `for` loop without a
condition, where `c_steps` stops): `c_inv I a`, as `c_loop`. The body proof ends with
`c_continue a'` when it is back at this state. -/
macro "c_inv" I:term:max a:term:max : tactic =>
  `(tactic| (show SafeN _ _ _ _ (RunState.running (Control.stmt _) _ _ _ _ _)
             refine SafeN.stmt_inv $I (fun _ _ => rfl) ?_ $a _ _ hS
             clear hS
             intro _ hle ih a _ _ hS
             replace hk := fun rv m' os' h' hq hH' => SafeN.le hle (hk rv m' os' h' hq hH')
             try replace hΓ := TableValid.le hle hΓ
             try replace hjoin := fun a' m' os' h' => SafeN.le hle (hjoin a' m' os' h')
             try replace hjoin0 := fun a' m' os' h' => SafeN.le hle (hjoin0 a' m' os' h')
             try replace ih0 := fun a' m' os' h' => SafeN.le hle (ih0 a' m' os' h')))

set_option hygiene false in
/-- Back at the head of an enclosing loop from inside an inner one. Before entering the
inner loop, save the enclosing loop's hypothesis with `have ih0 := ih`; `c_loop` and
`c_inv` keep `ih0` usable inside. -/
macro "c_continue_outer" a:term:max : tactic =>
  `(tactic| exact ih0 $a _ _ (St.pick_all hS (by c_pick_all)))

set_option hygiene false in
/-- Read an element of an array that lives in the frame: `c_index_frame hF harr`, where
`hF : F b = some blk` and `harr : ArrBlk tags el len blk`. Leaves the two bound checks. -/
macro "c_index_frame" hF:term:max harr:term:max : tactic =>
  `(tactic| (apply SafeN.index_frame (hS := hS) (hF := $hF) (harr := $harr)
             · rfl
             · rfl
             · rfl
             · rfl))

set_option hygiene false in
/-- `c_name i x hx`: give the name `x` to the integer held in the slot at position `i` of
the symbolic heap, with `hx : x = (its value)`. Prove what is needed about `x` from `hx`,
then `clear hx`: later steps carry the variable instead of the term. -/
macro "c_name" i:num x:ident hx:ident : tactic =>
  `(tactic| (obtain ⟨$x, $hx, hS⟩ := St.name_int hS (i := $i) rfl
             try dsimp only [IntKind.bits] at $x:ident
             c_norm_atoms))

open Lean Elab Tactic Meta in
/-- `c_forget x`: drop every hypothesis that states a fact about the variable `x`, other
than the symbolic heap `hS`. A value that was read and tested leaves several such facts
behind (an equivalence, bounds, the tests it passed); once what matters has been restated
(`have h : q + 1 ≤ o + n := by omega`), dropping them keeps `omega` from splitting on
disjunctions that no longer matter, which is what makes long straight-line code slow. -/
elab "c_forget" x:ident : tactic => withMainContext do
  let fv ← getFVarId x
  let mut toClear : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.fvarId == fv || d.userName == `hS then continue
    let ty ← instantiateMVars d.type
    if ty.containsFVar fv && (← isProp ty) then toClear := toClear.push d.fvarId
  let g ← (← getMainGoal).tryClearMany toClear
  replaceMainGoal [g]

set_option hygiene false in
/-- Start a body proof: name everything `BodyValid` quantifies over, in the order the
other tactics expect. -/
macro "c_intro" : tactic =>
  `(tactic| intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk)

set_option hygiene false in
/-- Read `a[i]` from an owned array: `c_arr_read hv` with `hv : vals j = some x` the fact
that the element is initialised. Leaves nothing when the bounds are linear arithmetic. -/
macro "c_arr_read" hv:term:max : tactic =>
  `(tactic| (apply SafeN.arr_index_read (hS := hS) (hv := $hv)
             · c_nth
             · rfl
             · rfl
             · rfl
             · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
             · rfl
             · c_side
             · c_side
             · c_side))

set_option hygiene false in
/-- Read `a[i]` from an owned array whose elements below some bound are all initialised:
`c_arr_read_from hinit` with `hinit : ∀ j, j < lim → ∃ x, vals j = some x`. Introduces the
element `x` with `hx : vals _ = some x` and `hcan : Canon _ x`. -/
macro "c_arr_read_from" hinit:term:max : tactic =>
  `(tactic| (apply SafeN.arr_index_read_init (hS := hS) (hinit := $hinit)
             · c_nth
             · rfl
             · rfl
             · rfl
             · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
             · rfl
             · c_side
             · c_side
             · c_side
             intro x hx hcan))

set_option hygiene false in
/-- Finish a function body: hand the final symbolic heap to the caller. -/
macro "c_exit" post:term : tactic =>
  `(tactic| (try dsimp [paramSlotsC, removeAt] at *;
             try simp only [sepList, emp] at *;
             exact body_exit hk hS $post))

/-! ## Conservative small-step SafeN stepper (backwards compatibility) -/

open Lean Elab Tactic in
set_option hygiene false in
/-- One conservative step of the SafeN executor. Handles deterministic reductions and
the core scalar/control rules while leaving calls, memory side conditions, and loop
invariants explicit. -/
elab "c_logic_step" : tactic => do
  let alternatives : Array (Array Syntax) := #[
    #[← `(tactic| apply SafeN.branch_int),
      ← `(tactic| all_goals (intro hc; first | exact absurd hc (by decide) | skip))],
    #[← `(tactic| apply SafeN.loop_cond_int),
      ← `(tactic| all_goals (intro hc; first | exact absurd hc (by decide) | skip))],
    #[← `(tactic| apply SafeN.read_var (hS := hS)), ← `(tactic| c_lookup),
      ← `(tactic| c_nth), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl)],
    #[← `(tactic| apply SafeN.assign (hS := hS)), ← `(tactic| c_nth),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_none (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_storage (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | (simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux]; decide)),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_some (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| intro; rfl), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_void (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_val (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| c_pop), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.fall_off (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.block_end (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.of_exprPure rfl)],
    #[← `(tactic| apply SafeN.of_det rfl)]]
  for tac in alternatives do
    let saved ← saveState
    try
      for step in tac do
        evalTactic step
        if (← getGoals).isEmpty then return
      return
    catch _ =>
      saved.restore
  throwError "c_logic_step: no SafeN small-step rule applies at the current goal"

macro "c_logic_steps" : tactic => `(tactic| repeat c_logic_step)

end C99.Logic

/- `c_step` and `c_run` are already unscoped tactics for AutoWP's `WPTerm` language.
   Scoped aliases make the `SafeN` symbolic executor available wherever requested. -/
namespace SepLogic.Stepper

scoped syntax (priority := 2000) "c_step" : tactic
scoped macro_rules
  | `(tactic| c_step) => `(tactic| c_exec_step)

scoped syntax (priority := 2000) "c_run" : tactic
scoped macro_rules
  | `(tactic| c_run) => `(tactic| c_exec_run)

end SepLogic.Stepper
