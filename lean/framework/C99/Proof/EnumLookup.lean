import C99.Semantics

/-!
# Computable Enumeration Lookup (`C99.Proof.EnumLookup`)

The operational model exposes `Sem.enumConst?` as a well-founded definition.  This structurally
recursive counterpart makes finite, source-derived enum projections usable in kernel computation.
-/

namespace C99.Proof

open C99

/-- Scan one enum's items, carrying the C implicit next value. -/
def scanEnumFast (nextVal : Int) (name : String) : List (String × Option Int) → Option Int
  | [] => none
  | (key, value?) :: rest =>
    let value := value?.getD nextVal
    if key == name then some value else scanEnumFast (value + 1) name rest

/-- A structurally recursive version of `Sem.enumConst?`. -/
def enumConstFast : TypeEnv → String → Option Int
  | [], _ => none
  | (_, .enumDef items _) :: rest, name =>
    match scanEnumFast 0 name items with
    | some value => some value
    | none => enumConstFast rest name
  | _ :: rest, name => enumConstFast rest name

/-- The fast lookup agrees with the enum lookup used by C expression semantics. -/
theorem enumConst_eq_fast (tags : TypeEnv) (name : String) :
    Sem.enumConst? tags name = enumConstFast tags name := by
  induction tags with
  | nil => unfold Sem.enumConst? enumConstFast; rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, defn⟩
    cases defn with
    | structDef _ _ => unfold Sem.enumConst? enumConstFast; exact ih
    | unionDef _ _ => unfold Sem.enumConst? enumConstFast; exact ih
    | enumDef items _ =>
      unfold Sem.enumConst? enumConstFast
      have hscan : ∀ (nextVal : Int) (xs : List (String × Option Int)),
          Sem.enumConst?.scan tl name nextVal xs =
            match scanEnumFast nextVal name xs with
            | some value => some value
            | none => Sem.enumConst? tl name := by
        intro nextVal xs
        induction xs generalizing nextVal with
        | nil => unfold Sem.enumConst?.scan scanEnumFast; rfl
        | cons item rest ihs =>
          rcases item with ⟨key, value?⟩
          unfold Sem.enumConst?.scan scanEnumFast
          dsimp only
          split
          · rfl
          · exact ihs _
      rw [hscan, ih]

end C99.Proof
