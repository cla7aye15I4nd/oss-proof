import C99.Spec
import C99.Sequencing

namespace C99.Sem.BinarySequencing

open Machine

/-- This certificate ranges over every checked-reachable prefix and every
enabled core transition. A successful core evaluation alone does not prove it. -/
def NoConflict (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  ∀ t, Star (Step p cfg ext) (s, fun _ => []) t →
    ∀ out, Sem.Step p cfg ext t.1 out → (advance p cfg t.2 t.1).isSome

private theorem projectTrace {p cfg ext s t}
    (cert : NoConflict p cfg ext s) (h : Star (Step p cfg ext) (s, fun _ => []) t) :
    Star (Sem.Step p cfg ext) s t.1 := by
  induction h with
  | refl => exact .refl _
  | tail pre tick ih =>
    obtain ⟨out, raw, rfl⟩ := tick
    obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.mp (cert _ pre _ raw)
    simpa [hh', Option.elim] using Star.tail ih raw

theorem safe_of_noConflict {p cfg ext s} (base : Sem.Safe p cfg ext s)
    (cert : NoConflict p cfg ext s) : Safe p cfg ext s := by
  intro t h bad
  have hraw := projectTrace cert h
  rw [bad] at hraw
  exact base .ub hraw rfl

private theorem liftTrace {p cfg ext s out} (cert : NoConflict p cfg ext s)
    (h : Star (Sem.Step p cfg ext) s out) :
    ∃ hist, Star (Step p cfg ext) (s, fun _ => []) (out, hist) := by
  induction h with
  | refl => exact ⟨_, .refl _⟩
  | tail _ raw ih =>
    obtain ⟨hist, pre⟩ := ih
    obtain ⟨hist', hh'⟩ := Option.isSome_iff_exists.mp (cert _ pre _ raw)
    exact ⟨hist', .tail pre ⟨_, raw, by simp [hh', Option.elim]⟩⟩

/-- Adding the checked-history guarantee to a safety theorem requires exactly
the dynamic conflict obligations on its reachable prefixes. -/
theorem safe_iff {p cfg ext s} :
    Safe p cfg ext s ↔ Sem.Safe p cfg ext s ∧ NoConflict p cfg ext s := by
  constructor
  · intro checked
    have cert : NoConflict p cfg ext s := by
      intro t ht out raw
      cases h : advance p cfg t.2 t.1 with
      | none =>
        have tick : Step p cfg ext t (.ub, t.2) := ⟨_, raw, by simp [h, Option.elim]⟩
        exact (checked _ (.tail ht tick) rfl).elim
      | some _ => rfl
    refine ⟨?_, cert⟩
    intro out trace bad
    obtain ⟨hist, lifted⟩ := liftTrace cert trace
    cases out with
    | ub => exact checked _ lifted rfl
    | _ => cases bad
  · rintro ⟨base, cert⟩
    exact safe_of_noConflict base cert

private inductive Observation where
  | value (n : Nat)
  | stuck
  | fuelExhausted
  | unexpectedResult
  deriving DecidableEq, Inhabited

/-- Choose actual core steps for these deterministic examples. Every choice
carries a Lean proof of a Sem.Step, including the chosen internal call frame. -/
private def choose (p : Prog) (s : RunState) : Option {out // Sem.Step p {} Libc.ExtStep s out} :=
  match hd : stepDet p {} s with
  | some (.next _) => some ⟨_, .det hd⟩
  | some (.callFn sym _ args _ _ _ _ m _ _) =>
    match hf : p.fns sym with
    | none => none
    | some fn =>
      match hc : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic args with
      | none => none
      | some vals =>
        let base (j : Nat) := UInt64.ofNat (64 * (m.nextBlock + j + 1))
        match hp : pushCallParams p.tags m base 0 (fn.params.zip (vals.take fn.params.length))
            (p.fnStatics sym ++ p.globalEnv) [] with
        | none => none
        | some (_, _, _) => some ⟨_, .call_internal hd hf hc hp⟩
  | none => match s, hd with
    | .running .., h => some ⟨_, .det_ub h⟩
    | _, _ => none
  | _ => none

private def observe (p : Prog) : Nat → RunState × History → Observation
  | _, (.ub, _) => .stuck
  | _, (.returned (.int _ v) _ _, _) => .value v.toNat
  | 0, _ => .fuelExhausted
  | fuel + 1, (s, h) =>
    match choose p s with
    | some out => observe p fuel ((advance p {} h s).elim (.ub, h) (out.val, ·))
    | none => .unexpectedResult

private def fn (name : String) (args : List Param) (value : CExpr) : TopItem :=
  .fnDef { name, params := args, retTy := .int .i32, body := .returnStmt (some value) }

private def evaluate (e : CExpr) (qOffset : Int64 := 0) (qTy : CTy := .int .i32) : Observation :=
  let (b, m) := Mem.empty.alloc 8 4 .rw .stack 16 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let (p, m) := m.alloc 8 8 .rw .stack 24 (fun i => (Mem.encodePtr b 0)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  let (q, m) := m.alloc 8 8 .rw .stack 32 (fun i => (Mem.encodePtr b qOffset)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  let globals : Env := [("i", b, .int .i32), ("p", p, .ptr (.int .i32)), ("q", q, .ptr qTy)]
  let unit : TU := ⟨"sequencing.c", [fn "entry" [] e, fn "increment" [] (.incDec .postInc (.var "i")),
    fn "identity" [⟨"x", .int .i32⟩] (.var "x")]⟩
  let prog := { progOfTUs [unit] with globalEnv := globals }
  match C99.Spec.callState prog globals m ⟨0, none, none⟩ "entry" [] with
  | some s => observe prog 96 (s, fun _ => [])
  | none => .unexpectedResult

private def i : CExpr := .var "i"
private def inc (e : CExpr) : CExpr := .incDec .postInc e
private def add (l r : CExpr) : CExpr := .binary .add l r
private def pVal : CExpr := .deref (.var "p")
private def qVal : CExpr := .deref (.var "q")

#guard evaluate (add i (inc i)) == .stuck
#guard evaluate (add (inc i) i) == .stuck
#guard evaluate (.assign .eq i (add i (.lit 1))) == .value 1
#guard evaluate (.comma (inc i) i) == .value 1
#guard evaluate (.logAnd (.lit 0) (add i (inc i))) == .value 0
#guard evaluate (add i (.comma (.lit 1) (inc i))) == .stuck
#guard evaluate (add pVal (inc qVal)) == .stuck
#guard evaluate (add pVal (inc qVal)) 4 == .value 0
#guard evaluate (add pVal (inc qVal)) 2 (.int .u8) == .stuck
#guard evaluate (add pVal (inc qVal)) 4 (.int .u8) == .value 0

-- The callee executes separately; the caller's operands resume with their
-- prior effects. Argument evaluation takes place before entering the callee.
#guard evaluate (add i (.call (.var "increment") [])) == .value 0
#guard evaluate (add i (.comma (.call (.var "increment") []) (inc i))) == .stuck
#guard evaluate (add i (.call (.var "identity") [inc i])) == .stuck

end C99.Sem.BinarySequencing
