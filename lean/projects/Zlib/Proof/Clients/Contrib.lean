import Zlib.Clients
import Zlib.Proof.Clients.MiniZipLayouts
import Zlib.Proof.Core.ProgLookup

namespace Zlib.Proof.Clients.Contrib

open C99 Zlib.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 2000000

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
    (fun tu => decide (((tuFnEntries tu).map Prod.fst).Nodup)) = true := rfl

/-- Each translated body can be called by its original name in the C99 execution model
for its translation unit, including static functions defined by the C headers. -/
theorem functionBody {tu : TU} (unit : tu ∈ Zlib.Clients.allFiles) {f : FnDef}
    (member : .fnDef f ∈ tu.items) : (Sem.progOfTUs [tu]).fns f.name = some f := by
  have nd : ((tuFnEntries tu).map Prod.fst).Nodup := of_decide_eq_true
    (List.all_eq_true.mp uniqueNames tu unit)
  have linked := lookup_of_member nd
    (show (f.name, f) ∈ tuFnEntries tu from List.mem_filterMap.mpr ⟨.fnDef f, member, rfl⟩)
  rw [← linked]
  simp only [Sem.progOfTUs, List.flatMap_cons, List.flatMap_nil, List.append_nil, tuFnEntries]
  congr 2

private theorem commandNames (cmd : Zlib.Clients.MiniZipCommand) :
    decide (((cmd.units.flatMap tuFnEntries).map Prod.fst).Nodup) = true ∧
      ((cmd.units.flatMap tuFnNames).all fun name =>
        !(Zlib.allFiles.flatMap tuFnNames).contains name) = true := by
  cases cmd <;> exact ⟨rfl, rfl⟩

/-- Both MiniZip executables can resolve every function of the linked libz model. -/
theorem commandLibzLookup (cmd : Zlib.Clients.MiniZipCommand) {name : String} {f : FnDef}
    (lookup : (Sem.progOfTUs Zlib.allFiles).fns name = some f) :
    (Sem.progOfTUs (Zlib.allFiles ++ cmd.units)).fns name = some f := by
  rw [progOfTUs_fns] at lookup ⊢
  rw [List.flatMap_append]
  exact lookup_append_some lookup

private theorem entryNames (tu : TU) : (tuFnEntries tu).map Prod.fst = tuFnNames tu := by
  simp [tuFnEntries, tuFnNames, List.map_filterMap]
  congr 1
  funext item
  cases item <;> rfl

/-- Every body from the executable, its MiniZip library and its I/O layer resolves to
its original definition in the same program as the libz entry points. -/
theorem commandClientLookup {cmd : Zlib.Clients.MiniZipCommand} {tu : TU} {f : FnDef}
    (unit : tu ∈ cmd.units) (member : .fnDef f ∈ tu.items) :
    (Sem.progOfTUs (Zlib.allFiles ++ cmd.units)).fns f.name = some f := by
  have entry : (f.name, f) ∈ cmd.units.flatMap tuFnEntries :=
    List.mem_flatMap.mpr ⟨tu, unit, List.mem_filterMap.mpr ⟨.fnDef f, member, rfl⟩⟩
  have name : f.name ∈ cmd.units.flatMap tuFnNames :=
    List.mem_flatMap.mpr ⟨tu, unit, List.mem_filterMap.mpr ⟨.fnDef f, member, rfl⟩⟩
  have disjoint := List.all_eq_true.mp (commandNames cmd).2 f.name name
  rw [progOfTUs_fns, List.flatMap_append]
  apply Eq.trans (lookup_append_none ?_)
  · exact lookup_of_member (of_decide_eq_true (commandNames cmd).1) entry
  · apply List.lookup_eq_none_iff.mpr
    intro pair hpair
    rcases List.mem_flatMap.mp hpair with ⟨file, files, hentry⟩
    have hn : pair.1 ∈ Zlib.allFiles.flatMap tuFnNames :=
      List.mem_flatMap.mpr ⟨file, files, entryNames file ▸ List.mem_map.mpr ⟨pair, hentry, rfl⟩⟩
    apply bne_iff_ne.mpr
    intro heq
    rw [← heq] at hn
    have hc := List.contains_iff_mem.mpr hn
    rw [hc] at disjoint
    contradiction

/-- The linked minizip executable resolves the writer object, embedded stream and
output buffer with the same layout as zip.c alone. -/
theorem commandWriterLayout :
    MiniZip.zipWriterLayoutAt
      (Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.minizip.units)).tags =
        MiniZip.zipWriterLayout := by
  rw [progOfTUs_tags, List.flatMap_append, collectTagEnv_append]
  cbv

/-- The linked miniunz executable resolves the reader object and embedded stream
with the same layout as unzip.c alone. -/
theorem commandReaderLayout :
    MiniZipReader.readerLayoutAt
      (Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.miniunz.units)).tags =
        MiniZipReader.readerLayout := by
  rw [progOfTUs_tags, List.flatMap_append, collectTagEnv_append]
  cbv

/-- The linked writer resolves the same enclosing struct definition as zip.c. -/
theorem commandWriterTag :
 (C99.Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.minizip.units)).tags.lookup "zip64_internal" =
 (C99.collectTagEnv Zlib.MiniZip.zip.sourceTU.items).lookup "zip64_internal" := by
 rw [progOfTUs_tags, List.flatMap_append, collectTagEnv_append]
 cbv

/-- The linked reader resolves the same enclosing struct definition as unzip.c. -/
theorem commandReaderTag :
 (C99.Sem.progOfTUs (Zlib.allFiles ++ Zlib.Clients.MiniZipCommand.miniunz.units)).tags.lookup "file_in_zip64_read_info_s" =
 (C99.collectTagEnv Zlib.MiniZip.unzip.sourceTU.items).lookup "file_in_zip64_read_info_s" := by
 rw [progOfTUs_tags, List.flatMap_append, collectTagEnv_append]
 cbv

end Zlib.Proof.Clients.Contrib
