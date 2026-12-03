import SepLogic.PCM.AutoPCM

/-!
# Arithmetic side conditions of the PCM stepper

C leaves signed overflow, an out-of-range shift and a division by zero undefined, so the
semantics gives such an operation no result and the stepper has to prove, at every signed `+`,
`-`, `*`, `/`, `%`, `<<`, that the result is defined. `pcm_step` proves it when the operands
alone decide it. When it follows from a branch guard or from the precondition
(`if (us >= 1000000) … size / (us / 1000000)`), or needs a bound on a masked value
(`(x & 255) << 8`), the tactics here prove it:

- `pcm_bound` proves a linear fact about machine integers. It collects the propositions about
  integers in the context (branch guards as the stepper leaves them, facts of the precondition),
  evaluates the integer kinds, and hands `omega` the exact linear description of every
  conversion it meets: `x.toInt` against `x.toNat`, the wrap-around of `BitVec.ofInt`, C's
  truncating `/` and `%` against floor division, the range of `x.toNat`, the bound of a mask.
- `pcm_arith_step` advances a goal that stands at a binary operator, deciding each condition of
  the operator's semantics with `pcm_bound`.

Nothing here is trusted: the tactics build ordinary proof terms.
-/

register_option pcm.arith.trace : Bool := {
  defValue := false
  descr := "print the linear problem `pcm_bound` hands to `omega`"
}

namespace SepLogic.PCM
open Lean Elab Tactic Meta

namespace Arith

theorem ite_pos {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- A signed reading against the unsigned one, below the sign bit. -/
theorem toInt_of_lt {w : Nat} (t : BitVec w) (h : 2 * t.toNat < 2 ^ w) :
    t.toInt = (t.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, ite_pos h]

/-- A signed reading against the unsigned one, with the sign bit set. -/
theorem toInt_of_ge {w : Nat} (t : BitVec w) (h : 2 ^ w ≤ 2 * t.toNat) :
    t.toInt = (t.toNat : Int) - ((2 ^ w : Nat) : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, ite_neg (by omega)]

/-- The range of a signed reading. -/
theorem toInt_range {w : Nat} (t : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ t.toInt ∧ t.toInt < (2 ^ (w - 1) : Int) :=
  ⟨BitVec.le_toInt t, BitVec.toInt_lt⟩

/-- The balanced remainder (the wrap-around of a signed conversion) of a value whose floor
remainder is in the lower half. -/
theorem bmod_of_lt (x : Int) (m : Nat) (h : x % (m : Int) < ((m : Int) + 1) / 2) :
    x.bmod m = x % (m : Int) := by
  rw [Int.bmod_def, ite_pos h]

/-- The wrap-around of a value that fits: none. -/
theorem bmod_of_range (x : Int) (m : Nat)
    (h : -((m : Int) / 2) ≤ x ∧ x < ((m : Int) + 1) / 2) : x.bmod m = x :=
  Int.bmod_eq_of_le h.1 h.2

theorem bmod_of_ge (x : Int) (m : Nat) (h : ((m : Int) + 1) / 2 ≤ x % (m : Int)) :
    x.bmod m = x % (m : Int) - (m : Int) := by
  rw [Int.bmod_def, ite_neg (by omega)]

/-- C's truncating division against floor division. -/
theorem tdiv_of_nonneg (a b : Int) (h : 0 ≤ a) : a.tdiv b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg h

theorem tdiv_of_neg (a b : Int) (h : a < 0) : a.tdiv b = -((-a) / b) := by
  have h' : (-a).tdiv b = (-a) / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [← h', Int.neg_tdiv, Int.neg_neg]

/-- C's remainder against the floor remainder. -/
theorem tmod_of_nonneg (a b : Int) (h : 0 ≤ a) : a.tmod b = a % b :=
  Int.tmod_eq_emod_of_nonneg h

theorem tmod_of_neg (a b : Int) (h : a < 0) : a.tmod b = -((-a) % b) := by
  have h' : (-a).tmod b = (-a) % b := Int.tmod_eq_emod_of_nonneg (by omega)
  rw [← h', Int.neg_tmod, Int.neg_neg]

/-- The sign and the size of a quotient of a non-negative number. `omega` knows the quotient
by a numeral; these are for the other divisors. -/
theorem ediv_of_pos (a b : Int) (h : 0 ≤ a ∧ 0 < b) : 0 ≤ a / b ∧ a / b ≤ a :=
  ⟨Int.ediv_nonneg h.1 (Int.le_of_lt h.2), Int.ediv_le_self b h.1⟩

theorem ediv_of_neg (a b : Int) (h : 0 ≤ a ∧ b < 0) : -a ≤ a / b ∧ a / b ≤ 0 := by
  have h1 : 0 ≤ a / (-b) := Int.ediv_nonneg h.1 (by omega)
  have h2 : a / (-b) ≤ a := Int.ediv_le_self (-b) h.1
  rw [Int.ediv_neg] at h1 h2
  omega

/-- The range of a floor remainder by a divisor that is not a numeral. -/
theorem emod_of_pos (a b : Int) (h : 0 < b) : 0 ≤ a % b ∧ a % b < b :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a h⟩

theorem emod_of_neg (a b : Int) (h : b < 0) : 0 ≤ a % b ∧ a % b < -b := by
  have h1 : 0 ≤ a % (-b) := Int.emod_nonneg a (by omega)
  have h2 : a % (-b) < -b := Int.emod_lt_of_pos a (by omega)
  rw [Int.emod_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- A power of two whose exponent is bounded: positive, and at most the power of the bound.
`omega` reads a power with an exponent that is not a numeral as an unknown; this is what a
shift `1 << (x & 7)` needs to be known about `2 ^ (x & 7)`. -/
theorem pow2_nat_of_le (e K : Nat) (h : e ≤ K) : 0 < (2 : Nat) ^ e ∧ (2 : Nat) ^ e ≤ 2 ^ K :=
  ⟨Nat.pow_pos (by decide), Nat.pow_le_pow_right (by decide) h⟩

theorem pow2_int_of_le (e K : Nat) (h : e ≤ K) : 0 < (2 : Int) ^ e ∧ (2 : Int) ^ e ≤ 2 ^ K := by
  have h1 := pow2_nat_of_le e K h
  have hc : ∀ n : Nat, (2 : Int) ^ n = (((2 : Nat) ^ n : Nat) : Int) := fun n => by
    rw [Int.natCast_pow]; rfl
  rw [hc e, hc K]
  exact ⟨Int.natCast_pos.mpr h1.1, Int.ofNat_le.mpr h1.2⟩

/-- Constants that make a hypothesis an arithmetic fact worth normalising. -/
def triggers : List Name :=
  [``C99.Sem.cmpOrd, ``BitVec.toInt, ``BitVec.toNat, ``BitVec.ofInt, ``BitVec.ofNat]

def blockers : List Name := [``SepLogic.PCM.WP, ``SepLogic.PCM.PCMSt]

def isArithProp (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOf ``LT.lt || ty.isAppOf ``LE.le || ty.isAppOf ``GE.ge || ty.isAppOf ``GT.gt ||
  ty.isAppOf ``Eq || ty.isAppOf ``Ne || ty.isAppOf ``Not || ty.isAppOf ``And ||
  ty.isAppOf ``Or || ty.isArrow

/-- The hypotheses a bound may depend on: propositions about integers. -/
def arithHyps : MetaM (Array FVarId) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if blockers.any (fun c => (ty.find? (·.isConstOf c)).isSome) then continue
    unless isArithProp ty do continue
    let isNum (e : Expr) : Bool := e.isConstOf ``Int || e.isConstOf ``Nat
    if triggers.any (fun c => (ty.find? (·.isConstOf c)).isSome) ||
        (ty.find? isNum).isSome then
      out := out.push d.fvarId
  return out

def isNumeral (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 || e.isRawNatLit

/-- The closed subterms that `omega` cannot read by itself. -/
partial def atoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if !e.hasLooseBVars &&
      (e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2 ||
        e.isAppOfArity ``Int.bmod 2 || e.isAppOfArity ``Int.tdiv 2 ||
        e.isAppOfArity ``Int.tmod 2 || e.isAppOfArity ``HAnd.hAnd 6 ||
        e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 ||
        (e.isAppOfArity ``HPow.hPow 6 && !isNumeral e.appArg!)) then acc.push e else acc
  match e with
  | .app f a => atoms a (atoms f acc)
  | .lam _ t b _ | .forallE _ t b _ => atoms b (atoms t acc)
  | .letE _ t v b _ => atoms b (atoms v (atoms t acc))
  | .mdata _ b | .proj _ _ b => atoms b acc
  | _ => acc

/-- The linear description of one atom, as proof terms: facts, and implications whose premise
decides which fact holds. `all` are the atoms of the goal. -/
def atomFacts (all : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let two (c1 c2 : Name) (x y : Expr) : Array Expr := #[mkApp2 (mkConst c1) x y, mkApp2 (mkConst c2) x y]
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w := e.appFn!.appArg!
    let x := e.appArg!
    let some n ← (try Meta.evalNat (← whnfD w) catch _ => pure none) | return #[]
    let ty ← mkAppM ``LT.lt #[e, mkNatLit (2 ^ n)]
    return #[← mkExpectedTypeHint (mkApp2 (mkConst ``BitVec.isLt) w x) ty]
  if e.isAppOfArity ``BitVec.toInt 2 then
    let w := e.appFn!.appArg!
    let t := e.appArg!
    -- a variable read only as signed: its range is all there is to know
    let unsignedToo := all.any fun a => a.isAppOfArity ``BitVec.toNat 2 && a.appArg! == t
    if t.isFVar && !unsignedToo then
      return #[mkApp2 (mkConst ``SepLogic.PCM.Arith.toInt_range) w t]
    return two ``SepLogic.PCM.Arith.toInt_of_lt ``SepLogic.PCM.Arith.toInt_of_ge w t
  let a := e.appFn!.appArg!
  let b := e.appArg!
  if e.isAppOfArity ``Int.bmod 2 then
    return #[mkApp2 (mkConst ``SepLogic.PCM.Arith.bmod_of_range) a b] ++
      two ``SepLogic.PCM.Arith.bmod_of_lt ``SepLogic.PCM.Arith.bmod_of_ge a b
  if e.isAppOfArity ``Int.tdiv 2 then
    return two ``SepLogic.PCM.Arith.tdiv_of_nonneg ``SepLogic.PCM.Arith.tdiv_of_neg a b
  if e.isAppOfArity ``Int.tmod 2 then
    return two ``SepLogic.PCM.Arith.tmod_of_nonneg ``SepLogic.PCM.Arith.tmod_of_neg a b
  let ty ← inferType e
  if e.isAppOfArity ``HPow.hPow 6 then
    -- `2 ^ x` with `x` not a numeral: bounded by the power of the first of the usual shift
    -- bounds that `x` is known to be within
    unless (← inferType b).isConstOf ``Nat do return #[]
    let isTwo := a.isAppOfArity ``OfNat.ofNat 3 && a.getAppArgs[1]!.consumeMData == mkRawNatLit 2
    unless isTwo do return #[]
    let thm ← if ty.isConstOf ``Nat then pure ``SepLogic.PCM.Arith.pow2_nat_of_le
      else if ty.isConstOf ``Int then pure ``SepLogic.PCM.Arith.pow2_int_of_le
      else return #[]
    return #[7, 15, 31, 63].map fun (k : Nat) => mkApp2 (mkConst thm) b (mkNatLit k)
  if e.isAppOfArity ``HAnd.hAnd 6 then
    unless ty.isConstOf ``Nat do return #[]
    return #[← mkAppOptM ``Nat.and_le_left #[a, b], ← mkAppOptM ``Nat.and_le_right #[a, b]]
  -- `omega` knows the quotient and the remainder by a numeral
  unless ty.isConstOf ``Int do return #[]
  if isNumeral b then return #[]
  if e.isAppOfArity ``HDiv.hDiv 6 then
    return two ``SepLogic.PCM.Arith.ediv_of_pos ``SepLogic.PCM.Arith.ediv_of_neg a b
  return two ``SepLogic.PCM.Arith.emod_of_pos ``SepLogic.PCM.Arith.emod_of_neg a b

/-- Evaluate the closed subterms that compute with integer kinds (`k.bits`, `k.signed`,
`usualArith k1 k2`, …): they are definitionally numerals, booleans and constructors. -/
def evalKinds (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if t.hasLooseBVars || t.hasFVar || t.hasMVar then return .continue
    let fn := t.getAppFn
    let some c := fn.constName? | return .continue
    unless c.getPrefix == ``Machine.IntKind && t.getAppNumArgs > 0 do return .continue
    let ty ← inferType t
    unless ty.isConstOf ``Machine.IntKind || ty.isConstOf ``Bool || ty.isConstOf ``Nat ||
        ty.isConstOf ``Int do return .continue
    let v ← reduce t
    if ty.isConstOf ``Nat then
      match ← (try Meta.evalNat v catch _ => pure none) with
      | some n => return .done (mkNatLit n)
      | none => return .continue
    return .done v)

/-- Evaluate the closed kind computations of a term that are themselves kinds
(`usualArith k1 k2`, `k.promote`): the result type of an operator, which the stepper leaves as
it was computed and which grows with every operator applied to the value. -/
def evalKindTerms (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if t.hasLooseBVars || t.hasFVar || t.hasMVar then return .continue
    let some c := t.getAppFn.constName? | return .continue
    unless c.getPrefix == ``Machine.IntKind && t.getAppNumArgs > 0 do return .continue
    unless (← inferType t).isConstOf ``Machine.IntKind do return .continue
    return .done (← reduce t))

/-- `evalKindTerms` on the target of a goal, when it has such a computation. -/
def normKinds (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let has := tgt.find? fun e =>
    e.isAppOf ``Machine.IntKind.usualArith || e.isAppOf ``Machine.IntKind.promote
  if has.isNone then return g
  let tgt' ← evalKindTerms tgt
  if tgt' == tgt then return g
  try g.replaceTargetDefEq tgt' catch _ => return g

/-- State the type of every bit-vector variable with its width as a numeral
(`BitVec IntKind.i64.bits` as `BitVec 64`), so that rewriting can match it. -/
def literalWidths (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``BitVec 1 do continue
    let w := ty.appArg!
    if w.hasFVar || w.hasMVar || isNumeral w then continue
    let some n ← (try Meta.evalNat (← whnfD w) catch _ => pure none) | continue
    g ← g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``BitVec) (mkNatLit n))
  return g

end Arith

/-- Normal form of machine arithmetic for `omega`: numerals and comparisons evaluated, the
conversions between integers and bit-vectors, masks and shifts by a numeral as arithmetic on
`Int` and `Nat`. -/
macro "pcm_arith_simp" : tactic => `(tactic|
  try simp only [C99.Sem.cmpOrd, Machine.IntKind.inRange, Machine.IntKind.minVal,
    Machine.IntKind.maxVal,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
    ite_eq_left_iff, ite_eq_right_iff, imp_false, Classical.not_not,
    not_true_eq_false, not_false_eq_true, false_imp_iff, true_imp_iff, reduceCtorEq,
    true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false,
    BitVec.ofInt_toInt, BitVec.toInt_ofInt, Int.bmod_bmod, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.reduceOfInt, BitVec.reduceOfNat, BitVec.reduceToInt, BitVec.reduceToNat,
    BitVec.reduceEq, BitVec.reduceNe,
    Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceLeDiff, Nat.reduceEqDiff,
    Int.reducePow, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceDiv,
    Int.reduceMod, Int.reduceTDiv, Int.reduceTMod, Int.reduceBmod, Int.reduceToNat, Int.reduceLT,
    Int.reduceLE, Int.reduceEq, Int.reduceNe])

/-- Run `omega` on a statement in the context of `g`. -/
def Arith.tryOmega (g : MVarId) (ty : Expr) : TacticM (Option Expr) := g.withContext do
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let s ← saveState
  try
    setGoals [m.mvarId!]
    withoutRecover <| evalTactic (← `(tactic| omega))
    unless (← getGoals).isEmpty do throwError "open"
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

/-- Replace the variables the stepper introduced for large values by what they stand for
(`_habv : _abv = …`, kept when `pcm.step.keepDefs` is set). -/
partial def Arith.substDefs (g : MVarId) : MetaM MVarId := do
  let h? ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.userName.eraseMacroScopes != `_habv then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Eq 3 && ty.appFn!.appArg!.isFVar
          && !ty.appArg!.containsFVar ty.appFn!.appArg!.fvarId! then
        return some d.fvarId
    return none
  match h? with
  | none => return g
  | some h =>
    -- not `subst`: it reduces the other side to see whether that is a variable, and the
    -- definition of a comparison with a large numeral does not survive being reduced
    match ← (try some <$> substCore g h (symm := false) catch _ => pure none) with
    | some (_, g') => Arith.substDefs g'
    | none => return g

/-- `pcm_guarded tac` runs `tac` and fails, as a tactic fails, where `tac` runs out of
recursion depth. `first` does not go on to its next alternative after that exception, and a
comparison of two terms that are not equal reaches it at a large numeral under a symbolic value
(`assumption` or `rfl` on `x % 4294967296`): guarded, the alternative after it is tried. -/
elab "pcm_guarded " t:tacticSeq : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun e => do
    if e.isMaxRecDepth then
      s.restore
      throwError "pcm_guarded: maximum recursion depth reached"
    else throw e

/-- Prove a linear fact about machine integers from the guards and preconditions in the
context.

The facts about the conversions are added from the inside out, and a fact that holds under a
premise (`0 ≤ a → a.tdiv b = a / b`) is added outright when the premise is already provable and
dropped when it is refutable, so that `omega` is left with few case distinctions. -/
elab "pcm_bound" : tactic => withMainContext do
  let g ← Arith.substDefs (← getMainGoal)
  let g ← Arith.literalWidths g
  let hyps ← g.withContext Arith.arithHyps
  let (_, g) ← g.revert hyps (preserveOrder := true)
  let g ← g.change (← Arith.evalKinds (← instantiateMVars (← g.getType)))
  setGoals [g]
  evalTactic (← `(tactic| pcm_arith_simp))
  let some g := (← getGoals).head? | return
  let (_, g) ← g.intros
  setGoals [g]
  let mut seen : Array Expr := #[]
  for _ in [0:8] do
    let some g := (← getGoals).head? | return
    let todo ← g.withContext do
      let mut acc := Arith.atoms (← instantiateMVars (← g.getType)) #[]
      for h in (← Arith.arithHyps) do
        acc := Arith.atoms (← instantiateMVars (← h.getType)) acc
      -- inner atoms first: what is known about them decides the premises of the outer ones
      pure acc.reverse
    let fresh := todo.filter (!seen.contains ·)
    if fresh.isEmpty then break
    let mut g := g
    let mut added := 0
    for e in fresh do
      if seen.contains e then continue
      seen := seen.push e
      for pf in (← g.withContext (Arith.atomFacts todo e)) do
        let ty ← g.withContext (inferType pf)
        let mut fact? : Option Expr := some pf
        let mut decided := false
        if ty.isArrow then
          let prem := ty.bindingDomain!
          if let some hp ← Arith.tryOmega g prem then
            fact? := some (mkApp pf hp)
            decided := true
          else if (← Arith.tryOmega g (mkNot prem)).isSome then
            fact? := none
          if pcm.arith.trace.get (← getOptions) then
            logInfo m!"PCM_BOUND premise {prem}: {if decided then "holds" else if fact?.isNone then "refuted" else "open"}"
        if let some fact := fact? then
          g ← (·.2) <$> (← g.assert `_hb (← g.withContext (inferType fact)) fact).intro1
          added := added + 1
        -- the case is known: the other cases of this atom are not needed
        if decided then break
    setGoals [g]
    if added == 0 then break
    -- bring the new facts into normal form: they may hold conversions of their own
    let hyps ← g.withContext Arith.arithHyps
    let (_, g1) ← g.revert hyps (preserveOrder := true)
    setGoals [g1]
    evalTactic (← `(tactic| pcm_arith_simp))
    let some g2 := (← getGoals).head? | return
    let (_, g3) ← g2.intros
    setGoals [g3]
  if pcm.arith.trace.get (← getOptions) then
    logInfo m!"PCM_BOUND {← getMainGoal}"
  evalTactic (← `(tactic| omega))

/-- Evaluate the integer-kind computations of the goal. -/
elab "pcm_eval_kinds" : tactic => withMainContext do
  let g ← getMainGoal
  let g ← g.change (← Arith.evalKinds (← instantiateMVars (← g.getType)))
  replaceMainGoal [g]

set_option hygiene false in
/-- Unfold the semantics of a binary operator on integers down to its conditions. -/
macro "pcm_arith_unfold" : tactic => `(tactic| (
  simp only [C99.Sem.applyBinary, C99.Sem.evalIntBinary, C99.Sem.valAsInt?,
    C99.CTy.isPtr, C99.CTy.unqual, C99.CTy.intKind?, C99.CTy.decay,
    Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.false_or, Bool.or_false,
    Bool.and_self, Bool.true_and, Bool.and_true, Bool.not_false, Bool.not_true,
    Option.bind_some, Option.map_some, bind, Option.bind, pure]
  pcm_eval_kinds
  simp only [C99.Sem.ofIntCast, C99.Sem.ofIntExact, C99.Sem.castVal, C99.CTy.isVoid,
    Machine.IntKind.inRange, Machine.IntKind.minVal, Machine.IntKind.maxVal,
    Bool.false_eq_true, ↓reduceIte, BEq.beq, bne, decide_true, decide_false,
    Option.bind_some, Option.map_some, bind, Option.bind, pure]
  pcm_eval_kinds
  simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, guard,
    Bool.decide_and, Bool.decide_eq_true]))

theorem Arith.canon_int {k : Machine.IntKind} {v : Machine.Val}
    (h : C99.Logic.Canon (.int k) v) : ∃ bv : BitVec k.bits, v = .int k bv := by
  cases v with
  | int k' bv => have hk' : k' = k := h; subst hk'; exact ⟨bv, rfl⟩
  | _ => exact absurd h (by simp [C99.Logic.Canon])

open Lean Elab Tactic Meta in
/-- A value under evaluation that is a variable known only to be a canonical integer (read
from a cell whose content the specification leaves open) becomes `.int k bv`: the form the
rules for operators and the preconditions of callees speak of. Fails if there is none. -/
elab "pcm_open_canon" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some st := tgt.find? (·.isAppOfArity ``C99.Sem.ExprState.ret 2)
    | throwError "pcm_open_canon: no value under evaluation"
  let mut xs : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``C99.Logic.Canon 2 && ty.appArg!.isFVar
        && ty.appFn!.appArg!.isAppOfArity ``C99.Logic.ScalarKind.int 1
        && st.containsFVar ty.appArg!.fvarId! && !xs.contains ty.appArg!.fvarId! then
      xs := xs.push ty.appArg!.fvarId!
  if xs.isEmpty then throwError "pcm_open_canon: no canonical integer variable under evaluation"
  for x in xs do
    let g ← getMainGoal
    g.withContext do
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).consumeMData
        if ty.isAppOfArity ``C99.Logic.Canon 2 && ty.appArg! == mkFVar x then
          let h ← Term.exprToSyntax d.toExpr
          evalTactic (← `(tactic| (
            obtain ⟨$(mkIdent `_bv):ident, _hv⟩ := SepLogic.PCM.Arith.canon_int $h
            subst _hv)))
          break

/-- Close `stepExprPure … = some _` at a binary operator: unfold the operator's semantics and
decide each of its conditions with `pcm_bound`. -/
macro "pcm_arith" : tactic => `(tactic| (
  pcm_arith_unfold
  repeat (first
    | pcm_guarded rfl
    | rw [SepLogic.PCM.Arith.ite_pos (by first | pcm_guarded assumption | pcm_bound)]
    | rw [SepLogic.PCM.Arith.ite_neg (by first | pcm_guarded assumption | pcm_bound)])))

/-- Advance a goal that stands at a binary operator whose result is defined because of a guard
or a precondition in the context. -/
macro "pcm_arith_step" : tactic => `(tactic| (
  try pcm_open_canon
  refine SepLogic.PCM.WP.of_exprPure (by
    unfold C99.Sem.stepExprPure
    dsimp only
    pcm_arith) ?_
  -- the result comes back as the components of a pair
  try dsimp only))

namespace Arith

open Lean Elab Tactic Meta

/-- The condition under which the operator the goal stands at is defined, when `pcm_arith`
cannot decide it: the condition of the first `if … then some _ else none` (or its negation,
for `if … then none else some _`) that is left of the operator's semantics. `openStep`, for a
goal that is not at a pure step of an expression, leaves the operator's equation as a goal
tagged `h`. -/
def needOf (g : MVarId) (openStep : Option (TSyntax `tactic) := none) :
    TacticM (Option Expr) := do
  let st ← saveState
  try
    setGoals [g]
    match openStep with
    | some t => evalTactic t
    | none => evalTactic (← `(tactic| apply SepLogic.PCM.WP.of_exprPure))
    let some eqg ← (← getGoals).findM? fun x => do
        return (← x.getTag).eraseMacroScopes.components.getLast? == some `h
      | throwError "no step goal"
    setGoals [eqg]
    if openStep.isNone then
      evalTactic (← `(tactic| (
        unfold C99.Sem.stepExprPure
        dsimp only)))
    evalTactic (← `(tactic| (
      pcm_arith_unfold
      repeat (first
        | rw [SepLogic.PCM.Arith.ite_pos (by pcm_bound)]
        | rw [SepLogic.PCM.Arith.ite_neg (by pcm_bound)]))))
    let some eqg := (← getGoals).head? | throwError "the step is decided"
    let tgt ← instantiateMVars (← eqg.getType)
    let isNone (e : Expr) : Bool := e.consumeMData.isAppOf ``Option.none
    let some ite := tgt.find? fun e =>
        e.isAppOfArity ``ite 5 && !e.hasLooseBVars && !e.getAppArgs[1]!.hasExprMVar &&
        (isNone e.getAppArgs[3]! || isNone e.getAppArgs[4]!)
      | throwError "no condition"
    let c := ite.getAppArgs[1]!
    let need := if isNone ite.getAppArgs[3]! then mkNot c else c
    st.restore
    return some need
  catch _ =>
    st.restore
    return none

/-- A hypothesis `_hneed : ¬ c`: this path reaches an operation that is not defined. -/
def undefinedPath? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if d.userName.eraseMacroScopes == `_hneed then
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Not 1 then return some ty.appArg!
  return none

/-- The condition of an undefined path and the guards it was reached under, as text: the
condition in the form `pcm_bound` gives to its hypotheses, the guards being the arithmetic
hypotheses that share a variable with it. -/
def describeNeed (g : MVarId) (c : Expr) : TacticM String := do
  let st ← saveState
  let out ← try
      g.withContext do
        let fvs := (collectFVars {} c).fvarIds
        let hyps ← (← arithHyps).filterM fun h => do
          let d ← h.getDecl
          if d.userName.eraseMacroScopes == `_hneed then return false
          let ty ← instantiateMVars d.type
          return fvs.any fun x => ty.containsFVar x
        let tmp ← mkFreshExprSyntheticOpaqueMVar c
        let tg ← literalWidths tmp.mvarId!
        let (_, tg) ← tg.revert hyps (preserveOrder := true)
        let tg ← tg.change (← evalKinds (← instantiateMVars (← tg.getType)))
        setGoals [tg]
        evalTactic (← `(tactic| pcm_arith_simp))
        match (← getGoals).head? with
        | some r => pure (toString (← ppExpr (← instantiateMVars (← r.getType))))
        | none => pure "True"
    catch _ => pure (toString (← g.withContext (ppExpr c)))
  st.restore
  return (out.replace "\n" " ").replace "  " " "

end Arith

open Lean Elab Tactic Meta in
/-- At a binary operator whose definedness `pcm_arith_step` cannot prove: split on the
condition. The first goal is the path on which the operation is not defined (hypothesis
`_hneed : ¬ c`), left where it stands; the second assumes `c` and is past the operator. Fails
on a path that already has such a hypothesis. -/
elab "pcm_arith_split" : tactic => withMainContext do
  let g ← getMainGoal
  if (← Arith.undefinedPath? g).isSome then
    throwError "pcm_arith_split: this path already reaches an undefined operation"
  evalTactic (← `(tactic| try pcm_open_canon))
  let g ← getMainGoal
  let some c ← Arith.needOf g | throwError "pcm_arith_split: no undecided condition"
  let (pos, neg) ← g.byCases c `_hneed
  setGoals [pos.mvarId]
  evalTactic (← `(tactic| pcm_arith_step))
  let after ← getGoals
  setGoals (neg.mvarId :: after)

end SepLogic.PCM
