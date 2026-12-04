import C99.Proof.LinkageLookup

namespace C99.Proof.LinkageLookup

open Sem

def functionNames (tu : TU) : List String := (tu.items.filterMap functionEntry).map Prod.fst

def prototypeNames (tu : TU) : List String := (tu.items.filterMap prototypeEntry).map Prod.fst

private def ownerEntry (env : Env) : TopItem → Option ((Bool × String) × Env)
  | .fnDef f => some ((true, f.name), env)
  | .globalDecl l d => if l.isExternDecl && d.init?.isNone then none else some ((false, d.name), env)
  | _ => none

private theorem lookup_unit (env : Env) (items : List TopItem) (key : String) :
    (items.filterMap (ownerEntry env)).lookup (true, key) =
      if ((items.filterMap functionEntry).map Prod.fst).contains key then some env else none := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [ownerEntry, functionEntry, List.filterMap_cons, List.map_cons,
                            List.contains_cons, ih] <;> try rfl
    · rename_i l d
      have hk : ((true, key) == (false, d.name)) = false := rfl
      cases l.isExternDecl && d.init?.isNone <;> simp [ih, List.lookup_cons, hk] <;> rfl
    · rename_i f
      by_cases he : key = f.name
      · simp [he]
      · have hn := beq_eq_false_iff_ne.mpr he
        have hp : ((true, key) == (true, f.name)) = false := beq_eq_false_iff_ne.mpr (by simp [he])
        simp [List.lookup_cons, hp, ih]
        change (if (_ : Bool) then some env else none) = (if key == f.name || (_ : Bool) then some env else none)
        rw [hn, Bool.false_or]

def owner (key : String) : List (List String × Env) → Option Env
  | [] => none
  | (names, scope) :: rest => if names.contains key then some scope else owner key rest

private theorem lookup_files (scopes : List (TU × Env)) (key : String) :
    (scopes.flatMap (fun (tu, e) => tu.items.filterMap (ownerEntry e))).lookup (true, key) =
      owner key (((scopes.map Prod.fst).map functionNames).zip (scopes.map Prod.snd)) := by
  induction scopes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨tu, sc⟩
    simp only [List.flatMap_cons, List.lookup_append, lookup_unit, List.map_cons, List.zip_cons_cons, owner]
    change (if (functionNames tu).contains key then some sc else none).or _ = _
    split <;> simp_all

/-- Look up the defining translation unit using only its function names. -/
theorem prog_fnStatics (tus : List TU) (scopes : List (TU × Env)) (key : String) :
    (progOfScopedTUs tus (some scopes)).fnStatics key =
      (owner key (((scopes.map Prod.fst).map functionNames).zip (scopes.map Prod.snd))).getD [] :=
  congrArg (·.getD []) (lookup_files scopes key)

end C99.Proof.LinkageLookup
