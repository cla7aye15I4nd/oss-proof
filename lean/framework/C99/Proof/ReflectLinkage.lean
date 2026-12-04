import C99.Semantics
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Lean
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

namespace C99.Proof

private instance : Lean.ToExpr Linkage where
  toTypeExpr := .const ``Linkage []
  toExpr l := .const (match l with
    | .export_ => ``Linkage.export_ | .hidden => ``Linkage.hidden
    | .static_ => ``Linkage.static_ | .staticInline => ``Linkage.staticInline
    | .extern_ => ``Linkage.extern_ | .externHidden => ``Linkage.externHidden
    | .dllImport => ``Linkage.dllImport) []

def quoteLinkageDecls (tus : List TU) : Lean.Expr :=
  Lean.toExpr (tus.map Sem.tuLinkageDecls)

/-- Reify the small linkage declaration table without normalizing function bodies.
The project checks its equality to the semantic table separately in the kernel. -/
macro "reflect_linkage_decls " tus:term : term =>
  `(by run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
         goal.assign (C99.Proof.quoteLinkageDecls $tus)
         return [])

open Sem

/-- A kernel-reducible check for the reserved prefix on qualified linkage names. -/
theorem startsWith_linkageMarker (s : String) : s.startsWith "#" = ['#'].isPrefixOf s.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [String.startsWith_string_iff, List.isPrefixOf_iff_prefix]
  rfl

private theorem ofList_lookup {α : Type} (xs : List (String × α)) (s : String) :
    (Std.TreeMap.ofList xs)[s]? = xs.reverse.lookup s := by
  rw [Std.TreeMap.ofList_eq_insertMany_empty, Std.TreeMap.getElem?_insertMany_list,
      List.findSomeRev?_eq_findSome?_reverse, List.lookup_eq_findSome?]
  simp only [Std.TreeMap.getElem?_emptyc, Option.or_none]
  congr 1
  funext p
  rcases p with ⟨k, v⟩
  by_cases h : k = s
  · subst k; simp
  · simp [h, Ne.symm h]

/-- Compute the aliases of one translation unit by scanning its declaration owners. -/
def linkageUnitAliases (decls : List (List (String × Linkage × Bool))) (unit : List (String × Linkage × Bool))
    (index : Nat) : Env :=
  let owners := decls.zipIdx.flatMap fun (items, i) => items.map fun (name, _) => (name, i)
  let external := decls.flatten.filterMap fun (name, linkage, _) =>
    if linkage == .static_ || linkage == .staticInline then none else some name
  unit.filterMap fun (name, linkage, object) =>
    if (linkage == .static_ || linkage == .staticInline) &&
        owners.lookup name != owners.reverse.lookup name &&
        (owners.lookup name != some index || external.contains name) then
      some (name, index, .typedef s!"#{index}#{name}" (if object then .ptr .void else .void))
    else none

/-- Compute the same tables as the executable linker using list lookups. -/
theorem fnAliasesFromDecls_scan (decls : List (List (String × Linkage × Bool))) :
    fnAliasesFromDecls decls = decls.zipIdx.map fun (unit, i) => linkageUnitAliases decls unit i := by
  simp only [fnAliasesFromDecls, linkageUnitAliases, ofList_lookup, List.reverse_reverse,
    Std.TreeSet.contains_ofList]

theorem fnAliasesFromDecls_getElem {decls : List (List (String × Linkage × Bool))} {i : Nat}
    (h : i < (fnAliasesFromDecls decls).length) :
    (fnAliasesFromDecls decls)[i] =
      linkageUnitAliases decls (decls[i]'(by simpa [fnAliasesFromDecls] using h)) i := by
  simp only [fnAliasesFromDecls_scan, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]

end C99.Proof
