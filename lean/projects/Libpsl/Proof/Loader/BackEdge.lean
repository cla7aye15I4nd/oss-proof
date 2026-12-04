import Libpsl.Proof.Loader.Prefix
import Libpsl.Proof.Loader.LoopAnnotation
import SepLogic.Hoare
import SepLogic.Rules

namespace Libpsl.Proof.Loader

open C99 C99.Sem C99.Proof C99.Logic Machine Libpsl.Psl

/-- Rewriting a local leaves the vector, its slots, and the still-live inline entries intact. -/
theorem MergePrefix.transportHeap {tags : TypeEnv} {m m' : Mem} {h : MergeHeader tags m}
    {original : List MergeEntry} (a : MergePrefix tags m h original)
    (kept : ∀ b blk, m.blocks b = some blk → blk.kind = .heap → m'.blocks b = m.blocks b) :
    ∃ h' : MergeHeader tags m', ∃ a' : MergePrefix tags m' h' original,
      h'.vector = h.vector ∧ h'.storage = h.storage ∧ h'.capacity = h.capacity ∧ h'.count = h.count ∧
      a'.past = a.past ∧ a'.last = a.last ∧ a'.todo = a.todo ∧ a'.n = a.n ∧ a'.it = a.it := by
  obtain ⟨_, vb, vk, _⟩ := h.object
  obtain ⟨_, ab, ak, _⟩ := h.array
  let hd := h.of_blocks_eq (kept _ _ vb vk) (kept _ _ ab ak)
  have slotEq (i : Nat) : Libpsl.Contract.vectorSlot? tags m' (.ptr hd.storage 0) i =
      Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) i := by
    unfold Libpsl.Contract.vectorSlot?
    exact readVal_blocks_eq (kept _ _ ab ak)
  have live (r : MergeEntry) (hr : r.Live tags m) : r.Live tags m' := by
    obtain ⟨_, _, he, hb, hk, _⟩ := hr.1
    cases he
    exact MergeEntry.live_of_blocks_eq hr (kept _ _ hb hk)
  have cursor : MergeCursorState tags m' hd (a.past ++ [a.last]) a.todo a.it := {
    separated := a.cursor.separated
    span := a.cursor.span
    keptSlot := fun i hi => (slotEq i).trans (a.cursor.keptSlot i hi)
    pendingSlot := fun j hj => (slotEq _).trans (a.cursor.pendingSlot j hj)
    keptLive := fun r hr => live r (a.cursor.keptLive r hr)
    pendingLive := fun r hr => live r (a.cursor.pendingLive r hr)
    distinctLive := a.cursor.distinctLive
  }
  let next : MergePrefix tags m' hd original :=
    ⟨a.past, a.last, a.todo, a.n, a.it, a.n_eq, cursor, a.sourceCursor, a.sourceOrder⟩
  exact ⟨hd, next, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem addCursorOne {old : BitVec 32} {i : Nat} (re : old.toInt = (i : Int))
    (bound : i < 2^31 - 1) :
    evalIntBinary .add (.int .i32 old) (.int .i32 1) =
      some (.int .i32 (BitVec.ofNat 32 (i + 1)), .int .i32) := by
  have hin : IntKind.i32.inRange (old.toInt + 1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold evalIntBinary
  dsimp only [valAsInt?, bind, Option.bind, pure, Pure.pure]
  rw [show IntKind.usualArith .i32 .i32 = .i32 by rfl]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  change ((ofIntExact .i32 (old.toInt + 1)).bind (fun v => some (v, CTy.int .i32))) = _
  have hof : ofIntExact .i32 (old.toInt + 1) = some (.int .i32 (BitVec.ofInt 32 (old.toInt + 1))) := by
    unfold ofIntExact
    simp only [IntKind.signed, hin, ↓reduceIte, IntKind.bits]
  rw [hof]
  change some (Val.int .i32 (BitVec.ofInt 32 (old.toInt + 1)), CTy.int .i32) = _
  rw [re]
  rfl

private theorem signedCursorLt {left right : BitVec 32} {i count : Nat}
    (l : left.toInt = (i : Int)) (r : right.toInt = (count : Int)) :
    evalIntBinary .lt (.int .i32 left) (.int .i32 right) =
      some (.int .i32 (if i < count then 1 else 0), .int .i32) := by
  exact (evalIntBinary_cmp_i32 .lt (by simp) left right).trans (by simp [cmpOrd, l, r])

/-- The loop head reads both C operands and makes the signed comparison against the
original count in the linked vector header. -/
theorem MergeHeader.guardExpr {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    (h : MergeHeader p.tags m) {iv : BitVec 32} {i : Nat} (rep : iv.toInt = (i : Int))
    (vs : LocalPtrSlot env m "v" (.ptr Libpsl.Contract.vectorTy) Libpsl.Contract.vectorTy (.ptr h.vector 0))
    (islot : LocalIntSlot env m "it" (.int .i32) .i32 iv) :
    PureExprSpec p cfg ext Q env blks m os [] suffixMergeForCond (fun v ty =>
      v = .int .i32 (if i < h.count then 1 else 0) ∧ ty = .int .i32) := by
  obtain ⟨cv, rd, pos, eqn⟩ := h.curSignedRead
  have castCount : cv.toInt = (h.count : Int) := by omega
  have cur : PureExprSpec p cfg ext Q env blks m os [] (.arrow (.var "v") "cur")
      (fun v ty => v = .int .i32 cv ∧ ty = .int .i32) := by
    apply ExprSpec.arrow (PureExprSpec.var_ptr vs (by intros; rfl)).to_expr
    rintro vp tp mem state mods ⟨⟨hv, ht⟩, hm, ho, hmods⟩
    subst vp tp mem state mods
    exact ⟨h.vector, 0, Libpsl.Contract.vectorTy, none, 20, .int .i32, .int .i32 cv, .int .i32,
      rfl, rfl, rfl, vectorCurLayout _, readSelection_scalar rfl rfl rd, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  apply PureExprSpec.binary_int (PureExprSpec.var_int islot (by intros; rfl)) cur
  exact signedCursorLt rep castCount

/-- The real loop step writes the incremented signed local and carries the already-advanced
prefix across its stack write. The bound comes from the vector's signed count. -/
theorem MergePrefix.backEdge {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {h : MergeHeader p.tags m} {original : List MergeEntry} (a : MergePrefix p.tags m h original)
    {iv : BitVec 32} {i : Nat} (advance : a.it = i + 1) (inside : i < h.count)
    (limit : h.count ≤ 2^31 - 1) (rep : iv.toInt = (i : Int))
    (slot : LocalIntSlot env m "it" (.int .i32) .i32 iv)
    (stack : ∀ b blk, env.lookup "it" = some (b, .int .i32) → m.blocks b = some blk → blk.kind = .stack) :
    ExprSpec p cfg ext Q env blks m os [] (.incDec .postInc (.var "it"))
      (fun v ty mem state mods => v = .int .i32 iv ∧ ty = .int .i32 ∧ state = os ∧
        LocalIntSlot env mem "it" (.int .i32) .i32 (BitVec.ofNat 32 a.it) ∧
        (∃ b, env.lookup "it" = some (b, .int .i32) ∧ mods = [⟨b, 0, 4⟩]) ∧
        ∃ h' : MergeHeader p.tags mem, ∃ a' : MergePrefix p.tags mem h' original,
          h'.vector = h.vector ∧ h'.storage = h.storage ∧ h'.capacity = h.capacity ∧ h'.count = h.count ∧
          a'.past = a.past ∧ a'.last = a.last ∧ a'.todo = a.todo ∧ a'.n = a.n ∧ a'.it = a.it) := by
  apply (ExprSpec.incDec_int_slot (op := .postInc) rfl slot (fun _ _ => rfl)
    (addCursorOne rep (by omega))).mono
  rintro v ty mem state mods ⟨bid, name, hv, ht, slot', frame, hos, hmods⟩
  refine ⟨hv, ht, hos, advance ▸ slot', ⟨bid, name, hmods⟩, a.transportHeap ?_⟩
  intro b blk hb heap
  apply frame.blocks_eq_of_notin (lt_nextBlock_of_some hb)
  intro eq
  subst b
  have isStack := stack bid blk name hb
  rw [heap] at isStack
  contradiction

end Libpsl.Proof.Loader
