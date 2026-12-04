import C99.Semantics

namespace C99.Proof.LinkageLookup

open C99.Sem

/-- A source name and all internal target names in the scope are distinct from the lookup key. -/
def stable (key : String) (scope : Env) : Bool :=
  (scope.lookup key).isNone && scope.all fun (_, _, ty) =>
    match ty with | .typedef target _ => target != key | _ => true

private theorem scopedFn_eq_key_iff {key : String} {scope : Env}
    (h : stable key scope = true) (name : String) :
    scopedFn scope name = key ↔ name = key := by
  obtain ⟨hkey, htargets⟩ := Bool.and_eq_true_iff.mp h
  have noKey := Option.isNone_iff_eq_none.mp hkey
  by_cases eq : name = key
  · subst name
    simp [scopedFn, noKey]
  · cases hfound : scope.lookup name with
    | none => simp [scopedFn, hfound]
    | some slot =>
      obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp hfound
      have hmem : (name, slot) ∈ scope := by simp [split]
      have ht := List.all_eq_true.mp htargets (name, slot) hmem
      rcases slot with ⟨b, ty⟩
      unfold scopedFn
      rw [hfound]
      split
      · next q he =>
        cases he
        simpa [eq] using ht
      · exact Iff.rfl

private def rename (scope : Env) : TopItem → TopItem
  | .fnDef f => .fnDef { f with name := scopedFn scope f.name }
  | .fnProto l r s ps v => .fnProto l r (scopedFn scope s) ps v
  | .globalDecl l d => .globalDecl l { d with name := scopedFn scope d.name }
  | x => x

def functionEntry : TopItem → Option (String × FnDef)
  | .fnDef f => some (f.name, f)
  | _ => none

def prototypeEntry : TopItem → Option (String × FnSig)
  | .fnDef f => some (f.name, f.retTy, f.params.map (·.ty), f.variadic)
  | .fnProto _ r n ps v => some (n, r, ps.map (·.ty), v)
  | _ => none

private def atKey {α : Type} (key : String) : Option (String × α) → Option α
  | some (name, val) => if key = name then some val else none
  | none => none

private theorem rename_function {scope : Env} {key : String} (h : stable key scope = true) (x : TopItem) :
    atKey key (functionEntry (rename scope x)) = atKey key (functionEntry x) := by
  cases x <;> try rfl
  rename_i f
  by_cases hk : f.name = key
  · have he := (scopedFn_eq_key_iff h f.name).mpr hk
    simp [rename, functionEntry, atKey, he, ← hk]
  · have he := mt (scopedFn_eq_key_iff h f.name).mp hk
    simp [rename, functionEntry, atKey, Ne.symm he, Ne.symm hk]

private theorem rename_prototype {scope : Env} {key : String} (h : stable key scope = true) (x : TopItem) :
    atKey key (prototypeEntry (rename scope x)) = atKey key (prototypeEntry x) := by
  cases x <;> try rfl
  all_goals
    simp only [rename, prototypeEntry, atKey]
    split
    · rename_i hnew
      have hold := (scopedFn_eq_key_iff h _).mp hnew.symm
      simp [hold]
    · rename_i hnew
      have hold := mt (scopedFn_eq_key_iff h _).mpr (Ne.symm hnew)
      simp [Ne.symm hold]

private theorem lookupEntries {α : Type} (key : String) (get : TopItem → Option (String × α))
    (xs : List TopItem) : (xs.filterMap get).lookup key = xs.findSome? (fun x => atKey key (get x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : get x with
    | none => simp [List.findSome?, he, atKey, ih]
    | some a =>
      rcases a with ⟨s, v⟩
      by_cases eq : key = s
      · simp [List.findSome?, he, atKey, eq]
      · have hbeq : (key == s) = false := beq_eq_false_iff_ne.mpr eq
        simp [List.findSome?, he, atKey, List.lookup_cons, ih, eq, hbeq]

private theorem scopeLookup {α : Type} {key : String} (get : TopItem → Option (String × α))
    {scope : Env} (tu : TU) (pres : ∀ x, atKey key (get (rename scope x)) = atKey key (get x)) :
    ((scopeTU tu scope).items.filterMap get).lookup key = (tu.items.filterMap get).lookup key := by
  unfold scopeTU
  split
  · rfl
  · change ((tu.items.map (rename scope)).filterMap get).lookup key = _
    simp only [lookupEntries, List.findSome?_map]
    congr 1
    funext x
    exact pres x

private theorem zippedLookup {α : Type} {key : String} (get : TopItem → Option (String × α))
    (stableLookup : ∀ tu s, stable key s = true →
      ((scopeTU tu s).items.filterMap get).lookup key = (tu.items.filterMap get).lookup key) :
    ∀ (tus : List TU) (scopes : List Env), scopes.length = tus.length → scopes.all (stable key) = true →
    (((tus.zip scopes).map (fun (tu, s) => scopeTU tu s)).flatMap (fun t => t.items.filterMap get)).lookup key =
      (tus.flatMap (fun t => t.items.filterMap get)).lookup key := by
  intro tus
  induction tus with
  | nil => intro scopes; cases scopes <;> simp
  | cons tu tus ih =>
    intro scopes hlen hst
    cases scopes with
    | nil => simp at hlen
    | cons s ss =>
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp hst
      simp [List.lookup_append, stableLookup tu s hs, ih ss (by simpa using hlen) hss]

private theorem linkedLookup {α : Type} {key : String} (get : TopItem → Option (String × α))
    (pres : ∀ {scope}, stable key scope = true → ∀ x, atKey key (get (rename scope x)) = atKey key (get x))
    (tus : List TU) (stableNames : (tuFnAliases tus).all (stable key) = true) :
    ((linkTUs tus).flatMap (fun t => t.items.filterMap get)).lookup key =
      (tus.flatMap (fun t => t.items.filterMap get)).lookup key := by
  unfold linkTUs fnScopes
  dsimp only
  split
  · rfl
  · simp only [Option.map_some, Option.getD_some, List.map_map]
    apply zippedLookup get (fun tu _ hs => scopeLookup get tu (pres hs))
    · simp [tuFnAliases, fnAliasesFromDecls]
    · exact stableNames

theorem functions {tus : List TU} {key : String} (h : (tuFnAliases tus).all (stable key) = true) :
    ((linkTUs tus).flatMap (fun tu => tu.items.filterMap functionEntry)).lookup key =
      (tus.flatMap (fun tu => tu.items.filterMap functionEntry)).lookup key :=
  linkedLookup functionEntry rename_function tus h

theorem prototypes {tus : List TU} {key : String} (h : (tuFnAliases tus).all (stable key) = true) :
    ((linkTUs tus).flatMap (fun tu => tu.items.filterMap prototypeEntry)).lookup key =
      (tus.flatMap (fun tu => tu.items.filterMap prototypeEntry)).lookup key :=
  linkedLookup prototypeEntry rename_prototype tus h

theorem prog_functions {tus : List TU} {key : String} (h : (tuFnAliases tus).all (stable key) = true) :
    (progOfTUs tus).fns key = (tus.flatMap (fun tu => tu.items.filterMap functionEntry)).lookup key := by
  change (((linkTUs tus).flatMap (·.items)).filterMap functionEntry).lookup key = _
  rw [List.filterMap_flatMap, functions h]

theorem prog_prototypes {tus : List TU} {key : String} (h : (tuFnAliases tus).all (stable key) = true) :
    (progOfTUs tus).fnProtos key =
      ((tus.flatMap (fun tu => tu.items.filterMap prototypeEntry)) ++ stdLibcProtos).lookup key := by
  change ((((linkTUs tus).flatMap (·.items)).filterMap prototypeEntry) ++ stdLibcProtos).lookup key = _
  simp only [List.filterMap_flatMap, List.lookup_append, prototypes h]

end C99.Proof.LinkageLookup
