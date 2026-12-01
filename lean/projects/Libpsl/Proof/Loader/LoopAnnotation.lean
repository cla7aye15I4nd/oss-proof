import Libpsl.Proof.Loader.Prefix
import Libpsl.Code.src.«psl.c»
import VCGen.AutoCore

/-! Annotation and state relation for the actual source `for` loop. -/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem VCGen Libpsl.Psl

/-- Read the loop cursor from the translated source's promoted local `it`. -/
def mergeLoopCursor? (s : SymState) : Option Nat := do
  let (.int .i32 value, .int .i32) ← VCGen.RegEnv.lookup s.regs "it" | none
  pure value.toNat

/-- The source loop's termination measure is the vector's unprocessed suffix length. -/
def mergeLoopMeasure (tags : C99.TypeEnv) (s : SymState) : Nat :=
  match VCGen.RegEnv.lookup s.regs "v", mergeLoopCursor? s with
  | some (.ptr vector _, _), some it =>
      match Libpsl.Contract.natField? tags s.mem (.ptr vector 0)
          Libpsl.Contract.vectorTy "cur" with
      | some count => count - it
      | none => 0
  | _, _ => 0

/-- The measure attached to the actual `for` loop strictly decreases when its cursor
increments while the vector's original `cur` field remains stable. -/
theorem mergeLoopMeasure_step {tags : C99.TypeEnv}
    {s s' : SymState} {vector : BlockId} {ty : CTy} {count it : Nat}
    (hv : VCGen.RegEnv.lookup s.regs "v" = some (.ptr vector 0, ty))
    (hv' : VCGen.RegEnv.lookup s'.regs "v" = some (.ptr vector 0, ty))
    (hcur : Libpsl.Contract.natField? tags s.mem (.ptr vector 0)
      Libpsl.Contract.vectorTy "cur" = some count)
    (hcur' : Libpsl.Contract.natField? tags s'.mem (.ptr vector 0)
      Libpsl.Contract.vectorTy "cur" = some count)
    (hit : mergeLoopCursor? s = some it)
    (hit' : mergeLoopCursor? s' = some (it + 1))
    (hbound : it < count) : mergeLoopMeasure tags s' < mergeLoopMeasure tags s := by
  unfold mergeLoopMeasure
  simp only [hv, hv', hit, hit']
  rw [hcur, hcur']
  simp
  omega

/-- SymState loop invariant: the changing locals agree with a memory-backed prefix, whose
cursor state reads the actual vector pointer slots. The initial source vector is represented
by `original`; `MergePrefix.sourceCursor` records that each iteration consumes exactly one
source entry. -/
def mergeLoopInvariant (tags : C99.TypeEnv) (_initial : SymState) (_fuel : Nat)
    (s : SymState) : Prop :=
  ∃ (original : List MergeEntry) (h : MergeHeader tags s.mem)
      (pfx : MergePrefix tags s.mem h original),
    (∃ ty, VCGen.RegEnv.lookup s.regs "v" = some (.ptr h.vector 0, ty)) ∧
    VCGen.RegEnv.lookup s.regs "n" =
      some (.int .i32 (BitVec.ofNat IntKind.i32.bits pfx.n), .int .i32) ∧
    VCGen.RegEnv.lookup s.regs "it" =
      some (.int .i32 (BitVec.ofNat IntKind.i32.bits pfx.it), .int .i32) ∧
    pfx.it ≤ h.count ∧ h.count ≤ 2 ^ 31 - 1 ∧ h.count = original.length ∧
    pfx.it < 2 ^ 32

/-- Under the loop invariant, `cur - it` is exactly the number of source entries left. -/
theorem mergeLoopMeasure_eq_todo {tags : C99.TypeEnv}
    {initial : SymState} {fuel : Nat} {s : SymState}
    (hinv : mergeLoopInvariant tags initial fuel s) :
    ∃ (original : List MergeEntry) (h : MergeHeader tags s.mem)
      (pfx : MergePrefix tags s.mem h original),
      mergeLoopMeasure tags s = pfx.todo.length := by
  rcases hinv with ⟨original, h, pfx, ⟨ty, hv⟩, _, hit,
    hle, hsigned, hcount, hlim⟩
  have hcur : Libpsl.Contract.natField? tags s.mem (.ptr h.vector 0)
      Libpsl.Contract.vectorTy "cur" = some h.count := by
    exact h.curField
  have hcursor : mergeLoopCursor? s = some pfx.it := by
    simp [mergeLoopCursor?, hit, BitVec.toNat_ofNat]
    have hlim' : pfx.it < 2 ^ IntKind.i32.bits := by simpa [IntKind.bits] using hlim
    rw [Nat.mod_eq_of_lt hlim']
  refine ⟨original, h, pfx, ?_⟩
  unfold mergeLoopMeasure
  simp only [hv, hcursor]
  rw [hcur]
  simp
  have hspan := pfx.sourceCursor
  omega

/-- Annotate preorder loop 0 in the real source body with the memory-backed prefix. -/
def suffixMergeLoopConfig (tags : C99.TypeEnv) : AnnConfig where
  loops := fun
    | 0 => some ⟨mergeLoopInvariant tags, mergeLoopMeasure tags⟩
    | _ => none

def suffixMergeAnnotated (tags : C99.TypeEnv) : AnnStmt :=
  annotateCStmt (suffixMergeLoopConfig tags) pslTU_fn_suffix_merge_duplicates.body

/-- The syntactic condition in the actual translated C `for` loop. -/
def suffixMergeForCond : CExpr :=
  .binary .lt (.var "it") (.arrow (.var "v") "cur")

private def firstSome {α : Type} : List (Option α) → Option α
  | [] => none
  | some x :: _ => some x
  | none :: xs => firstSome xs

def findForCondFuel : Nat → CStmt → Option CExpr
  | 0, _ => none
  | _ + 1, .forStmt _ cond? _ _ => cond?
  | n + 1, .block ss => firstSome (ss.map (findForCondFuel n))
  | n + 1, .ifStmt _ t f? => firstSome [findForCondFuel n t, f?.bind (findForCondFuel n)]
  | n + 1, .whileStmt _ body => findForCondFuel n body
  | n + 1, .doWhileStmt body _ => findForCondFuel n body
  | n + 1, .switchStmt _ body => findForCondFuel n body
  | n + 1, .caseStmt _ body => findForCondFuel n body
  | n + 1, .defaultStmt body => findForCondFuel n body
  | n + 1, .labelStmt _ body => findForCondFuel n body
  | _ + 1, _ => none

/-- The condition recovered from the source AST is precisely `it < v->cur`. -/
theorem suffixMergeForCond_source :
    findForCondFuel 8 pslTU_fn_suffix_merge_duplicates.body = some suffixMergeForCond := by
  rfl

theorem erase_suffixMergeAnnotated (tags : C99.TypeEnv) :
    AnnStmt.erase (suffixMergeAnnotated tags) = pslTU_fn_suffix_merge_duplicates.body := by
  unfold suffixMergeAnnotated
  exact erase_annotateCStmt (suffixMergeLoopConfig tags)
    pslTU_fn_suffix_merge_duplicates.body

end Libpsl.Proof.Loader
