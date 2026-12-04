import C99.Proof.ReflectLinkage

namespace C99.Proof.LinkageIndex

open Sem

/-- Stable partition by the low bits of the string's byte length.
Within a leaf, declarations keep their original order. -/
inductive Index (α : Type) where
  | leaf (entries : List α)
  | branch (bit : Nat) (off on : Index α)
  deriving Lean.ToExpr

def build {α : Type} (name : α → String) : Nat → List α → Index α
  | 0, xs => .leaf xs
  | n + 1, xs =>
    let bit := fun x => (name x).utf8ByteSize.testBit n
    .branch n (build name n (xs.filter (fun x => !bit x))) (build name n (xs.filter bit))

def bucket {α : Type} (key : String) : Index α → List α
  | .leaf xs => xs
  | .branch n off on => if key.utf8ByteSize.testBit n then bucket key on else bucket key off

private theorem preserves {α β : Type} {key : String} {name : α → String} {obs : List α → β}
    (filter : ∀ (xs : List α) (p : String → Bool), p key = true →
      obs (xs.filter (fun x => p (name x))) = obs xs) (depth : Nat) (xs : List α) :
    obs (bucket key (build name depth xs)) = obs xs := by
  induction depth generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [build, bucket]
    split
    · next h => exact (ih _).trans (filter xs (fun s => s.utf8ByteSize.testBit n) h)
    · next h => exact (ih _).trans (filter xs (fun s => !s.utf8ByteSize.testBit n) (by simpa using h))

private theorem filtered_lookup {α : Type} (key : String) (xs : List (String × α))
    (p : String → Bool) (h : p key = true) :
    (xs.filter (fun x => p x.1)).lookup key = xs.lookup key := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, val⟩
    by_cases he : key = s
    · subst s; simp [h]
    · have kb := beq_eq_false_iff_ne.mpr he
      cases hp : p s <;> simp [hp, List.lookup_cons, kb, ih]

private theorem filtered_contains (key : String) (xs : List String) (p : String → Bool) (h : p key = true) :
    (xs.filter p).contains key = xs.contains key := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
  simp [h]

def owners (decls : List (List (String × Linkage × Bool))) :=
  decls.zipIdx.flatMap fun (ds, i) => ds.map fun (name, _) => (name, i)

def externals (decls : List (List (String × Linkage × Bool))) :=
  decls.flatten.filterMap fun (name, l, _) => if l == .static_ || l == .staticInline then none else some name

structure Tables where
  owner : Index (String × Nat)
  external : Index String
  deriving Lean.ToExpr

def tables (decls : List (List (String × Linkage × Bool))) : Tables :=
  ⟨build Prod.fst 5 (owners decls), build id 5 (externals decls)⟩

def scope (t : Tables) (unit : List (String × Linkage × Bool)) (i : Nat) : Env :=
  unit.filterMap fun (name, l, object) =>
    let entries := bucket name t.owner
    let first := entries.lookup name
    if (l == .static_ || l == .staticInline) && first != entries.reverse.lookup name &&
        (first != some i || (bucket name t.external).contains name) then
      some (name, i, .typedef s!"#{i}#{name}" (if object then .ptr .void else .void))
    else none

theorem aliases (decls : List (List (String × Linkage × Bool))) :
    fnAliasesFromDecls decls = decls.zipIdx.map fun (unit, i) => scope (tables decls) unit i := by
  rw [fnAliasesFromDecls_scan]
  congr 1
  funext ⟨unit, i⟩
  unfold scope linkageUnitAliases
  dsimp only
  congr 1
  funext ⟨name, l, object⟩
  have first := preserves (name := Prod.fst) (filtered_lookup (α := Nat) name) 5 (owners decls)
  have last := preserves (name := Prod.fst) (obs := fun xs => xs.reverse.lookup name)
    (fun xs p h => by rw [← List.filter_reverse]; exact filtered_lookup name _ p h) 5 (owners decls)
  have ex := preserves (name := id) (key := name) (obs := fun xs => xs.contains name)
    (filtered_contains name) 5 (externals decls)
  dsimp only [tables]
  simp only [first, last, ex]
  rfl

/-- Construct a small, balanced index outside the kernel. The project independently
checks that these literal buckets match the semantic declarations. -/
macro "reflect_linkage_index " ds:term : term =>
  `(by run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
         goal.assign (Lean.toExpr (C99.Proof.LinkageIndex.tables $ds))
         return [])

end C99.Proof.LinkageIndex
