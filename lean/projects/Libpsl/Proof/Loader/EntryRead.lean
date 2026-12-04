import Libpsl.Proof.Loader.ActualKeepStore
import Libpsl.Proof.Loader.MergeFlags
import SepLogic.Hoare
import SepLogic.Rules

/-! Evaluation of the vector subscript in the comparator, flag merge, and duplicate release. -/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic

/-- Evaluate the entire expression `v->entry[index]` from the caller's C local slots. -/
theorem MergeHeader.entryReadExpr {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    (h : MergeHeader p.tags m) {index : String} {i : Nat} {iv : BitVec 32} {out : Val}
    (vslot : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy) Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (islot : LocalIntSlot env m index (.int .i32) .i32 iv) (rep : iv.toInt = (i : Int))
    (bounded : i < h.capacity)
    (stored : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) i = some out) :
    PureExprSpec p cfg ext Q env blks m os [] (.index (.arrow (.var "v") "entry") (.var index))
      (fun v ty => v = out ∧ ty = Libpsl.Contract.entryPtrTy.decay) := by
  have base : PureExprSpec p cfg ext Q env blks m os [] (.arrow (.var "v") "entry")
      (fun v ty => v = .ptr h.storage 0 ∧ ty = (CTy.ptr Libpsl.Contract.entryPtrTy).decay) := by
    refine ExprSpec.arrow (PureExprSpec.var_ptr vslot (by intros; rfl)).to_expr ?_
    rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
    subst vp tp m1 os1 mods1
    have rd : readVal p.tags m h.vector 8 (.ptr Libpsl.Contract.entryPtrTy) = some (.ptr h.storage 0) := by
      simpa [Libpsl.Contract.field?, vectorEntryFieldLayout] using h.entryField
    exact ⟨h.vector, 0, Libpsl.Contract.vectorTy, none, 8, .ptr Libpsl.Contract.entryPtrTy,
      .ptr h.storage 0, _, rfl, rfl, rfl, vectorEntryFieldLayout _, readSelection_scalar rfl rfl rd,
      ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨blk, hb, _, _, arrayBounds⟩ := h.array
  have span := (inBounds_iff.mp arrayBounds).2
  have width : sizeofTy p.tags Libpsl.Contract.entryPtrTy = 8 := by simp [Libpsl.Contract.entryPtrTy]
  simp only [width, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add] at span
  have limit := blk.sizeLt
  have hbound := vslot.subscriptBound_arrow_ptr (protos := p.fnProtos)
    (Libpsl.Proof.Loader.vectorEntryFieldLayout p.tags)
  refine ExprSpec.index base.to_expr ?_
  rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
  subst vp tp m1 os1 mods1
  refine (PureExprSpec.var_int (prog := p) (cfg := cfg) (ext := ext) (Q := Q) (os := os)
    (blks := blks) (mods := []) islot (by intros; rfl)).to_expr.mono ?_
  rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
  subst vp tp m1 os1 mods1
  exact ⟨Libpsl.Contract.entryPtrTy, .i32, iv.toInt, h.storage, vectorSlotOffset p.tags i, none, out,
    _, rfl, rfl, (by rw [hbound]; exact evalPtrAdd_vectorSlot hb rep (by omega) (by omega)),
    readSelection_scalar rfl rfl (vectorSlot_readVal stored), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩


def mergeFlagExpr (index : String) : CExpr :=
  .arrow (.index (.arrow (.var "v") "entry") (.var index)) "flags"

/-- The full compound assignment starts with the source lvalue expression, reads the pending
entry's flags, and writes their bitwise union back to the retained inline structure. -/
theorem mergeFlags_expr {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    (h : MergeHeader p.tags m) {left right : MergeEntry} {n it : Nat} {vn vi : BitVec 32}
    (vs : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy) Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (ns : LocalIntSlot env m "n" (.int .i32) .i32 vn) (si : LocalIntSlot env m "it" (.int .i32) .i32 vi)
    (nr : vn.toInt = (n : Int)) (ir : vi.toInt = (it : Int)) (nb : n < h.capacity) (ib : it < h.capacity)
    (ls : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) n = some (.ptr left.object 0))
    (rs : Libpsl.Contract.vectorSlot? p.tags m (.ptr h.storage 0) it = some (.ptr right.object 0))
    (ll : left.Live p.tags m) (rr : right.Live p.tags m)
    (perm : ∀ blk, m.blocks left.object = some blk → blk.perm = .rw) :
    ExprSpec p cfg ext Q env blks m os [] (.assign .orEq (mergeFlagExpr "n") (mergeFlagExpr "it"))
      (fun value ty mem state mods => value = .int .u8 (left.flags ||| right.flags) ∧ ty = .int .u8 ∧
        writeVal m left.object 139 (.int .u8) value = some mem ∧ state = os ∧
        mods = [⟨left.object, 139, 1⟩]) := by
  have lhs : PureLvalSpec p cfg ext Q env blks m os [] (mergeFlagExpr "n")
      (fun b off ty _ => b = left.object ∧ off = 139 ∧ ty = .int .u8) := by
    apply LvalSpec.arrow (h.entryReadExpr vs ns nr nb ls).to_expr
    rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
    subst vp tp m1 os1 mods1
    exact ⟨left.object, 0, Libpsl.Contract.entryTy, none, 139, .int .u8, _, rfl, rfl, rfl,
      entryFlagsLayout _, selectionOrigin_scalar_field rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have rhs : PureExprSpec p cfg ext Q env blks m os [] (mergeFlagExpr "it")
      (fun v t => v = .int .u8 right.flags ∧ t = .int .u8) := by
    apply ExprSpec.arrow (h.entryReadExpr vs si ir ib rs).to_expr
    rintro vp tp m1 os1 mods1 ⟨⟨hv, ht⟩, hm, hos, hmods⟩
    subst vp tp m1 os1 mods1
    have read : readVal p.tags m right.object 139 (.int .u8) = some (.int .u8 right.flags) := by
      simpa [Libpsl.Contract.field?, entryFlagsLayout] using rr.2.2.2.2.2.1
    exact ⟨right.object, 0, Libpsl.Contract.entryTy, none, 139, .int .u8, .int .u8 right.flags, .int .u8,
      rfl, rfl, rfl, entryFlagsLayout _, readSelection_scalar rfl rfl read, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  intro fs ctx k cont
  apply WPTerm.of_exprPure rfl
  refine lhs (.assignLhsF .orEq (mergeFlagExpr "it") :: fs) ctx k ?_
  rintro b off ty _ m1 os1 mods1 ⟨⟨hb, hoff, ht⟩, hm, ho, hmods⟩
  subst b off ty m1 os1 mods1
  apply WPTerm.of_exprPure rfl
  refine rhs (.assignRhsF .orEq left.object 139 (.int .u8) :: fs) ctx k ?_
  rintro rv rt m2 os2 mods2 ⟨⟨hv, ht⟩, hm, ho, hmods⟩
  subst rv rt m2 os2 mods2
  obtain ⟨_, mem, write, step, _, _⟩ :=
    mergeFlags_store (cfg := cfg) (env := env) (fs := fs) ll rr perm (mods := []) rfl
  exact WPTerm.of_exprPure step (cont _ _ mem os _ ⟨rfl, rfl, write, rfl, rfl⟩)

end Libpsl.Proof.Loader
