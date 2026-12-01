import SepLogic.Rules

/-! Continue transfers to the loop continuation after releasing block scopes. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Describe how `continue` unwinds its continuation, without involving memory. -/
def contInfo : Env → List BlockId → Cont →
    Option (Option CExpr × Option CExpr × CStmt × Bool × Env × List BlockId × List BlockId × Cont)
  | env, blks, .stmts _ rest => contInfo env blks rest
  | env, blks, .switchCont rest => contInfo env blks rest
  | _, blks, .blockEnd savedEnv savedBlks rest =>
    (contInfo savedEnv savedBlks rest).map fun (c, s, bd, d, e, b, acc, k) =>
      (c, s, bd, d, e, b, blks ++ acc, k)
  | env, blks, .loop c? stp? body isDo rest => some (c?, stp?, body, isDo, env, blks, [], rest)
  | _, _, .stop _ => none
  | _, _, .callFrame _ _ _ _ _ _ _ => none

theorem unwindContinue_eq (m : Mem) (env : Env) (blks : List BlockId) (k : Cont) :
    unwindContinue m env blks k =
      (contInfo env blks k).map fun (c?, stp?, bd, d, e, b, acc, k') =>
        (c?, stp?, bd, d, e, b, m.freeStack acc, k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts _ rest ih => simpa [unwindContinue, contInfo] using ih m env blks
  | switchCont rest ih => simpa [unwindContinue, contInfo] using ih m env blks
  | loop _ _ _ _ rest ih => simp [unwindContinue, contInfo, freeStack_nil]
  | blockEnd savedEnv savedBlks rest ih =>
    simp only [unwindContinue, contInfo, ih]
    cases contInfo savedEnv savedBlks rest with
    | none => rfl
    | some r =>
      obtain ⟨c, s, bd, d, e, b, acc, k'⟩ := r
      simp [freeStack_append]
  | callFrame _ _ _ _ _ _ _ _ => rfl

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Execute `continue`, releasing the slots for scopes being unwound. -/
theorem SafeN.continue_stmt {n : Nat} {atoms atoms' : List HProp} {F : PMem}
    {acc : List BlockId} {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    {env e' : Env} {blks b' : List BlockId} {m : Mem} {os : OSState} {k k' : Cont}
    (hinfo : contInfo env blks k = some (c?, stp?, body, isDo, e', b', acc, k'))
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n (loopNext c? stp? body isDo e' b' m' os k')) :
    SafeN prog cfg ext n (.running (.stmt .continueStmt) env blks m os k) := by
  refine SafeN.of_det (s' := loopNext c? stp? body isDo e' b' (m.freeStack acc) os k') ?_
    (hk _ (hS.pops hp))
  have hd : stepDet prog cfg (.running (.stmt .continueStmt) env blks m os k) =
      (unwindContinue m env blks k).map fun (c?, stp?, b, d, e', b', m', k') =>
        .next (loopNext c? stp? b d e' b' m' os k') := rfl
  rw [hd, unwindContinue_eq, hinfo]
  rfl

end

end C99.Logic
