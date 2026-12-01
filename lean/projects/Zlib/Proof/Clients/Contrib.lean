import Zlib.Clients
import C99.Semantics

namespace Zlib.Proof.Clients.Contrib

open C99
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private def definitions (tu : TU) : List (String × FnDef) :=
  tu.items.filterMap fun
    | .fnDef f => some (f.name, f)
    | _ => none

private theorem lookup_of_member {α : Type} {xs : List (String × α)} {n : String} {f : α}
    (unique : (xs.map Prod.fst).Nodup) (member : (n, f) ∈ xs) : xs.lookup n = some f := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    rcases x with ⟨name, value⟩
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp member with eq | tail
    · cases eq
      simp
    · have ne : n ≠ name := by
        rintro rfl
        exact unique.1 (List.mem_map.mpr ⟨(_, f), tail, rfl⟩)
      have h : (n == name) = false := by simp [ne]
      simpa [List.lookup, h] using ih unique.2 tail

private theorem uniqueNames : Zlib.Clients.allFiles.all
    (fun tu => decide (((definitions tu).map Prod.fst).Nodup)) = true := by
  cbv

/-- Each translated body can be called by its original name in the C99 execution model
for its translation unit, including static functions defined by the C headers. -/
theorem functionBody {tu : TU} (unit : tu ∈ Zlib.Clients.allFiles) {f : FnDef}
    (member : .fnDef f ∈ tu.items) : (Sem.progOfTUs [tu]).fns f.name = some f := by
  have nd : ((definitions tu).map Prod.fst).Nodup := of_decide_eq_true
    (List.all_eq_true.mp uniqueNames tu unit)
  have linked := lookup_of_member nd
    (show (f.name, f) ∈ definitions tu from List.mem_filterMap.mpr ⟨.fnDef f, member, rfl⟩)
  rw [← linked]
  simp only [Sem.progOfTUs, List.flatMap_cons, List.flatMap_nil, List.append_nil, definitions]
  congr 2

end Zlib.Proof.Clients.Contrib
