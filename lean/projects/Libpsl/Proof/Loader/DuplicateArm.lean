import Libpsl.Proof.Loader.Duplicate
import Libpsl.Proof.Loader.EntryRead
import Libpsl.Code.src.«psl.c»

namespace Libpsl.Proof.Loader

open C99 C99.Sem C99.Spec C99.Proof C99.Logic Machine Libpsl.External Libpsl.Psl

private def duplicateStatements : List CStmt := [
  .expr (.assign .orEq (mergeFlagExpr "n") (mergeFlagExpr "it")),
  .expr (.call (.var "free") [.index (.arrow (.var "v") "entry") (.var "it")])]

def duplicateArm : CStmt := .block duplicateStatements

/-- Read the duplicate arm from the concrete parsed function. -/
theorem duplicateArm_source :
    (match pslTU_fn_suffix_merge_duplicates.body with
     | .block [_, _, _, .forStmt _ _ _ (.block [.ifStmt _ arm _]), _] => some arm
     | _ => none) = some duplicateArm := by rfl

/-- Both statements of the duplicate branch evaluate on the concrete vector and entries.
The abstract next cursor records the next iteration, before the outer loop increments its local. -/
theorem MergePrefix.duplicateArmSpec {p : Prog} {cfg : PointerConfig} {m : Mem} {os : OSState}
    {ext : ExtHandler} {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    (hc : CoreLibcContracts ext) {h : MergeHeader p.tags m} {original : List MergeEntry}
    (a : MergePrefix p.tags m h original) {e : MergeEntry} {tail : List MergeEntry}
    (pending : a.todo = e :: tail) (size : h.count ≤ h.capacity) {vn vi : BitVec 32}
    (vs : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy) Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (ns : LocalIntSlot env m "n" (.int .i32) .i32 vn) (si : LocalIntSlot env m "it" (.int .i32) .i32 vi)
    (nr : vn.toInt = (a.n : Int)) (ir : vi.toInt = (a.it : Int))
    (writable : ∀ blk, m.blocks a.last.object = some blk → blk.perm = .rw)
    (keepSeparate : h.vector ≠ a.last.object ∧ h.storage ≠ a.last.object)
    (freeSeparate : h.vector ≠ e.object ∧ h.storage ≠ e.object)
    (vlocal : ∀ b, env.lookup "v" = some (b, .ptr Libpsl.Contract.vectorTy) → b ≠ a.last.object)
    (ilocal : ∀ b, env.lookup "it" = some (b, .int .i32) → b ≠ a.last.object)
    (noShadow : env.lookup "free" = none) (noEnum : enumConst? p.tags "free" = none)
    (proto : p.fnProtos "free" = some (.void, [.ptr .void], false)) (external : p.fns "free" = none) :
    StmtSpec p cfg ext Q env blks m os duplicateArm (fun locals ids after state =>
      locals = env ∧ ids = blks ∧ state = os ∧
      FrameMod m after (fun b => b = a.last.object ∨ b = e.object) ∧
      ∃ h' : MergeHeader p.tags after, ∃ a' : MergePrefix p.tags after h' original,
        h'.vector = h.vector ∧ h'.storage = h.storage ∧ h'.capacity = h.capacity ∧ h'.count = h.count ∧
        a'.n = a.n ∧ a'.it = a.it + 1 ∧ a'.todo = tail ∧ a'.last.flags = a.last.flags ||| e.flags) := by
  obtain ⟨ls, rs, _, mSet, mFree, write, _, stored, freed, safe, released, only, next⟩ :=
    a.duplicateEffects (cfg := cfg) (os := os) hc pending writable keepSeparate freeSeparate env []
  have cur := a.cursor
  rw [pending] at cur
  have before := a.n_lt_it
  have span := cur.span
  simp only [List.length_cons] at span
  have ib : a.it < h.capacity := by omega
  have flags := mergeFlags_expr (cfg := cfg) (ext := ext) (Q := Q) (blks := []) (os := os)
    h vs ns si nr ir (Nat.lt_trans before ib) ib ls rs (cur.keptLive _ (by simp))
    (cur.pendingLive _ (by simp)) writable
  let updated := h.of_blocks_eq (writeVal_blocks_ne write keepSeparate.1) (writeVal_blocks_ne write keepSeparate.2)
  have afterV := vs.preserve_frameMod (FrameMod.of_writeVal write) (fun b _ hl _ => vlocal b hl)
  have afterI := si.preserve_frameMod (FrameMod.of_writeVal write) (fun b _ hl _ => ilocal b hl)
  have arg := updated.entryReadExpr (cfg := cfg) (ext := ext) (Q := Q) (blks := []) (os := os)
    afterV afterI ir ib stored
  have call : ExprSpec p cfg ext Q env [] mSet os []
      (.call (.var "free") [.index (.arrow (.var "v") "entry") (.var "it")])
      (fun _ _ mem state _ => mem = mFree ∧ state = os) := by
    apply ExprSpec.call_ext noShadow noEnum proto external
      (Pargs := fun args mem state => args = [(.ptr e.object 0, Libpsl.Contract.entryPtrTy.decay)] ∧
        mem = mSet ∧ state = os)
    · apply ExprListSpec.singleton
      exact arg.to_expr.mono (fun _ _ _ _ _ ⟨⟨hv, ht⟩, hm, ho, _⟩ => ⟨by rw [hv, ht], hm, ho⟩)
    · rintro _ _ _ ⟨rfl, rfl, rfl⟩
      exact ⟨_, rfl, ⟨_, _, _, released⟩, safe, fun v mem state out => (only v mem state out).2⟩
  have body : StmtsSpec p cfg ext Q env [] m os duplicateStatements (fun locals ids mem state =>
      locals = env ∧ ids = [] ∧ mem = mFree ∧ state = os) := by
    refine StmtsSpec.cons (StmtSpec.expr flags) ?_
    rintro _ _ mem state ⟨rfl, rfl, v, _, _, hv, _, hw, ho, _⟩
    subst v state
    have he := Option.some.inj (hw.symm.trans write)
    subst mem
    exact StmtsSpec.singleton ((StmtSpec.expr call).mono (fun _ _ _ _ ⟨he, hi, _, _, _, hm, ho⟩ =>
      ⟨he, hi, hm, ho⟩))
  apply (StmtSpec.block_cons body).mono
  rintro _ _ _ _ ⟨rfl, rfl, _, _, _, rfl, _, rfl, rfl, rfl⟩
  rw [freeStack_nil_eq]
  exact ⟨rfl, rfl, rfl, (FrameMod.of_writeVal write).trans (FrameMod.of_free freed), next⟩

end Libpsl.Proof.Loader
