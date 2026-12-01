import Libpsl.Proof.Loader.MergeFlags
import Libpsl.Proof.Loader.DuplicateFree
import Libpsl.Proof.Loader.Prefix

namespace Libpsl.Proof.Loader

open C99 C99.Sem Machine Libpsl.External

private theorem flagsAt_map_away (xs : List MergeEntry) (bid : BlockId) (z : BitVec 8)
    (away : bid ∉ xs.map MergeEntry.object) : xs.map (MergeEntry.flagsAt bid z) = xs := by
  conv => rhs; rw [← List.map_id xs]
  apply List.map_eq_map_iff.mpr
  intro e he
  have different : e.object ≠ bid := fun eq => away (List.mem_map.mpr ⟨_, he, eq⟩)
  simp [MergeEntry.flagsAt, different]

/-- After the comparator selects the duplicate arm, the retained and pending slot values supply
both operands. The C compound assignment and the external release leave a prefix for the next
iteration with the same header, array, and original count. -/
theorem MergePrefix.duplicateEffects {p : Prog} {cfg : PointerConfig} {m : Mem} {os : OSState}
    {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {h : MergeHeader p.tags m} {original : List MergeEntry} (a : MergePrefix p.tags m h original)
    {e : MergeEntry} {tail : List MergeEntry} (pending : a.todo = e :: tail)
    (writeable : ∀ blk, m.blocks a.last.object = some blk → blk.perm = .rw)
    (keepSeparate : h.vector ≠ a.last.object ∧ h.storage ≠ a.last.object)
    (freeSeparate : h.vector ≠ e.object ∧ h.storage ≠ e.object)
    (env : Env) (fs : List ExprFrame) :
    Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) a.n = some (.ptr a.last.object 0) ∧
    Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) a.it = some (.ptr e.object 0) ∧
    readVal p.tags m e.object 139 (.int .u8) = some (.int .u8 e.flags) ∧
    ∃ mSet mFree, writeVal m a.last.object 139 (.int .u8) (.int .u8 (a.last.flags ||| e.flags)) = some mSet ∧
      stepExprPure p cfg env m []
        (.ret (.rval (.int .u8 e.flags) (.int .u8)) (.assignRhsF .orEq a.last.object 139 (.int .u8) :: fs)) =
        some (.ret (.rval (.int .u8 (a.last.flags ||| e.flags)) (.int .u8)) fs, mSet,
          [⟨a.last.object, 139, 1⟩]) ∧
      Libpsl.Contract.vectorSlot? p.tags mSet (.ptr h.storage 0) a.it = some (.ptr e.object 0) ∧
      mSet.free e.object = some mFree ∧
      ¬ext "free" [.ptr e.object 0] mSet os .ub ∧ ext "free" [.ptr e.object 0] mSet os (.ok .void mFree os) ∧
      (∀ rv m' os', ext "free" [.ptr e.object 0] mSet os (.ok rv m' os') →
        rv = .void ∧ m' = mFree ∧ os' = os) ∧
      ∃ h' : MergeHeader p.tags mFree, ∃ a' : MergePrefix p.tags mFree h' original,
        h'.vector = h.vector ∧ h'.storage = h.storage ∧ h'.capacity = h.capacity ∧ h'.count = h.count ∧
        a'.n = a.n ∧ a'.it = a.it + 1 ∧ a'.todo = tail ∧ a'.last.flags = a.last.flags ||| e.flags := by
  have cursor := a.cursor
  rw [pending] at cursor
  have hlast := cursor.keptSlot a.past.length (by simp)
  have hhead := cursor.pendingSlot 0 (by simp)
  have hlive := cursor.keptLive a.last (by simp)
  have hrlive := cursor.pendingLive e (by simp)
  obtain ⟨flagsRead, mSet, hw, sourceStep, _, _⟩ :=
    mergeFlags_store (cfg := cfg) (env := env) (fs := fs) hlive hrlive writeable (mods := []) rfl
  refine ⟨?_, ?_, flagsRead, mSet, ?_⟩
  · rw [a.n_eq]
    simpa using hlast
  · exact hhead
  let z := a.last.flags ||| e.flags
  obtain ⟨hSet, sv, sa, sc, sn, afterWrite⟩ :=
    cursor.afterFlagWrite hw keepSeparate.1 keepSeparate.2
  have nd := cursor.distinctLive
  simp only [List.map_append, List.map_cons] at nd
  have nodupKept := (List.nodup_append.mp nd).1
  have cross := (List.nodup_append.mp nd).2.2
  have absentPast : a.last.object ∉ a.past.map MergeEntry.object := by
    intro already
    exact (List.nodup_append.mp nodupKept).2.2 _ already _ (by simp) rfl
  have absentPending : a.last.object ∉ (e :: tail).map MergeEntry.object := by
    intro member
    exact cross _ (by simp) _ member rfl
  have mapped : MergeCursorState p.tags mSet hSet (a.past ++ [{a.last with flags := z}]) (e :: tail) a.it := by
    rw [List.map_append, flagsAt_map_away _ _ _ absentPast,
      flagsAt_map_away _ _ _ absentPending] at afterWrite
    simpa [MergeEntry.flagsAt, z] using afterWrite
  obtain ⟨slot, safe, mFree, freed, released, only, h', fv, fa, fc, fn_, finalCursor⟩ :=
    mapped.freeDuplicate hc (sv ▸ freeSeparate.1) (sa ▸ freeSeparate.2)
  let a' := a.remove pending z finalCursor
  exact ⟨mFree, hw, sourceStep, sa ▸ slot, freed, safe, released, only, h', a',
    fv.trans sv, fa.trans sa, fc.trans sc, fn_.trans sn, rfl, rfl, rfl, rfl⟩

end Libpsl.Proof.Loader
