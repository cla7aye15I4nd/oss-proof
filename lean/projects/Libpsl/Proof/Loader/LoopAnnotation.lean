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

/-- The actual loop head after C's `n = 0, it = 1` initializer satisfies the annotated
prefix invariant when the incoming vector has a concrete, live pointer-array inventory. -/
theorem mergeLoopInvariant_initial
    {tags : C99.TypeEnv} {initial s : SymState} {fuel : Nat}
    {h : MergeHeader tags s.mem} {original : List MergeEntry}
    {first : MergeEntry} {tail : List MergeEntry}
    (entriesEq : original = first :: tail)
    (count : h.count = original.length)
    (countBound : h.count ≤ 2 ^ 31 - 1)
    (allSlots : ∀ i (hi : i < original.length),
      Libpsl.Contract.vectorSlot? tags s.mem (.ptr h.storage 0) i =
        some (.ptr original[i].object 0))
    (allLive : ∀ r, r ∈ original → r.Live tags s.mem)
    (distinct : (original.map MergeEntry.object).Nodup)
    (vreg : ∃ ty, VCGen.RegEnv.lookup s.regs "v" =
      some (.ptr h.vector 0, ty))
    (nreg : VCGen.RegEnv.lookup s.regs "n" =
      some (.int .i32 0, .int .i32))
    (itreg : VCGen.RegEnv.lookup s.regs "it" =
      some (.int .i32 1, .int .i32)) :
    mergeLoopInvariant tags initial fuel s := by
  let cursor : MergeCursorState tags s.mem h [first] tail 1 :=
    MergeCursorState.initial entriesEq count allSlots allLive (by simpa [entriesEq] using distinct)
  let pfx : MergePrefix tags s.mem h original := MergePrefix.initial entriesEq cursor
  refine ⟨original, h, pfx, vreg, nreg, itreg, ?_, countBound, count, ?_⟩
  · simp [pfx, MergePrefix.initial, count, entriesEq]
  · simp [pfx, MergePrefix.initial]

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

/-- The concrete vector header layout fixes `cur` at byte 20 for every tag environment. -/
theorem vectorCurLayout (tags : C99.TypeEnv) :
    fieldLayout? tags Libpsl.Contract.vectorTy "cur" = some (20, .int .i32) := by
  simp [fieldLayout?, Libpsl.Contract.vectorTy, CTy.unqual, findStructField, sizeofTy,
    alignofTy,
    CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

private theorem readValI32Shape {tags : C99.TypeEnv} {m : Mem} {b : BlockId}
    {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off (.int .i32) = some v) :
    ∃ bv, v = .int .i32 bv := by
  cases hblk : m.blocks b with
  | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk] at h
  | some blk =>
    cases halign : Mem.isAligned blk off IntKind.i32.align with
    | false =>
      simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, guard] at h
      have hfail : (failure : Option Unit) = none := rfl
      rw [hfail] at h
      simp at h
    | true =>
      cases hbytes : m.readBytes b off IntKind.i32.bytes with
      | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes] at h
      | some bytes =>
        cases hdecode : Mem.decodeInt IntKind.i32 bytes with
        | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] at h
        | some decoded =>
          have h' : some (.int .i32 decoded) = some v := by
            simpa [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] using h
          exact ⟨decoded, (Option.some.inj h').symm⟩

/-- `MergeHeader.curField` gives the actual signed integer read used by the C loop. -/
theorem MergeHeader.curSignedRead {tags : C99.TypeEnv} {m : Mem}
    (h : MergeHeader tags m) :
    ∃ value : BitVec IntKind.i32.bits,
      Sem.readVal tags m h.vector (Int64.ofInt 20) (.int .i32) =
        some (.int .i32 value) ∧ 0 ≤ value.toInt ∧ value.toInt.toNat = h.count := by
  have hcur := h.curField
  cases hread : Sem.readVal tags m h.vector (Int64.ofInt 20) (.int .i32) with
  | none =>
      have hread' : Sem.readVal tags m h.vector 20 (.int .i32) = none := by simpa using hread
      simp [Libpsl.Contract.natField?, Libpsl.Contract.field?, vectorCurLayout, hread'] at hcur
  | some value =>
      obtain ⟨bv, hv⟩ := readValI32Shape hread
      subst value
      have hread' : Sem.readVal tags m h.vector 20 (.int .i32) =
          some (.int .i32 bv) := by simpa using hread
      have hnat :
          (if 0 ≤ bv.toInt then some bv.toInt.toNat else none) = some h.count := by
        simpa [Libpsl.Contract.natField?, Libpsl.Contract.field?, vectorCurLayout,
          hread', IntKind.signed] using hcur
      have hnonneg : 0 ≤ bv.toInt := by
        by_cases hnonneg : 0 ≤ bv.toInt
        · exact hnonneg
        · have hfalse : False := by simp [hnonneg] at hnat
          exact False.elim hfalse
      have hcount : bv.toInt.toNat = h.count := by
        simpa [hnonneg] using hnat
      exact ⟨bv, rfl, hnonneg, hcount⟩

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

/-- Find the keep arm of the merge loop: its `else` expression is the compaction store. -/
def findMergeKeepExprFuel : Nat → CStmt → Option CExpr
  | 0, _ => none
  | _ + 1, .forStmt _ _ _ (.block (.ifStmt _ _ (some (.expr expr)) :: _)) => some expr
  | n + 1, .block ss => firstSome (ss.map (findMergeKeepExprFuel n))
  | n + 1, .ifStmt _ t f? => firstSome [findMergeKeepExprFuel n t, f?.bind (findMergeKeepExprFuel n)]
  | n + 1, .whileStmt _ body => findMergeKeepExprFuel n body
  | n + 1, .doWhileStmt body _ => findMergeKeepExprFuel n body
  | n + 1, .switchStmt _ body => findMergeKeepExprFuel n body
  | n + 1, .caseStmt _ body => findMergeKeepExprFuel n body
  | n + 1, .defaultStmt body => findMergeKeepExprFuel n body
  | n + 1, .labelStmt _ body => findMergeKeepExprFuel n body
  | _ + 1, _ => none

def findForStepFuel : Nat → CStmt → Option CExpr
  | 0, _ => none
  | _ + 1, .forStmt _ _ step? _ => step?
  | n + 1, .block ss => firstSome (ss.map (findForStepFuel n))
  | n + 1, .ifStmt _ t f? => firstSome [findForStepFuel n t, f?.bind (findForStepFuel n)]
  | n + 1, .whileStmt _ body => findForStepFuel n body
  | n + 1, .doWhileStmt body _ => findForStepFuel n body
  | n + 1, .switchStmt _ body => findForStepFuel n body
  | n + 1, .caseStmt _ body => findForStepFuel n body
  | n + 1, .defaultStmt body => findForStepFuel n body
  | n + 1, .labelStmt _ body => findForStepFuel n body
  | _ + 1, _ => none

/-- The actual nonduplicate C branch performs the kept-slot store `entry[++n] = entry[it]`. -/
def suffixMergeKeepExpr : CExpr :=
  .assign .eq
    (.index (.arrow (.var "v") "entry") (.incDec .preInc (.var "n")))
    (.index (.arrow (.var "v") "entry") (.var "it"))

theorem suffixMergeKeepExpr_source :
    findMergeKeepExprFuel 8 pslTU_fn_suffix_merge_duplicates.body =
      some suffixMergeKeepExpr := by
  rfl

/-- The actual loop back edge increments the promoted cursor with C post-increment. -/
theorem suffixMergeForStep_source :
    findForStepFuel 8 pslTU_fn_suffix_merge_duplicates.body =
      some (.incDec .postInc (.var "it")) := by
  rfl

/-- The condition recovered from the source AST is precisely `it < v->cur`. -/
theorem suffixMergeForCond_source :
    findForCondFuel 8 pslTU_fn_suffix_merge_duplicates.body = some suffixMergeForCond := by
  rfl

/-- The real loop condition reads the promoted `it`, then the `cur` field through the
promoted vector pointer, and performs the signed C comparison. This bridge isolates the
memory facts needed to discharge the actual VCGen head expression. -/
theorem suffixMergeForCond_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {regs : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {b : BlockId} {off : Nat} {itBV curBV : BitVec IntKind.i32.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hv : regs.lookup "v" = some (.ptr b 0, .ptr Libpsl.Contract.vectorTy))
    (hit : regs.lookup "it" = some (.int .i32 itBV, .int .i32))
    (hblk : ∃ blk, m.blocks b = some blk)
    (hlayout : fieldLayout? prog.tags Libpsl.Contract.vectorTy "cur" =
      some (off, .int .i32))
    (hread : Sem.readVal prog.tags m b (Int64.ofInt off) (.int .i32) =
      some (.int .i32 curBV)) :
    vcExprR prog cfg contracts baseEnv
      { regs := regs, stack := stk, mem := m, os := os } [] [] suffixMergeForCond K =
      vcBinary cfg prog.tags m .lt (.int .i32 itBV) (.int .i32)
        (.int .i32 curBV) (.int .i32)
        (fun rv rt => K rv rt { regs := regs, stack := stk, mem := m, os := os } [] []) := by
  rcases hblk with ⟨blk, hblk⟩
  simp only [Libpsl.Contract.vectorTy] at hlayout
  unfold suffixMergeForCond
  rw [vcExprR_binary_mk]
  simp [vcExprR_var_mk, vcExprR_arrow_mk, vcVarCont, hv, hit, hblk, hlayout, hread,
    vcReadHeapPlace, isScalarPlaceTy, isNonAggRvalTy, vcSelect, vcSelectedValue,
    Sem.selectionOrigin, PtrOrigin.covers, CTy.isArray,
    Libpsl.Contract.vectorTy, CTy.unqual, CTy.decay]

/-- The loop rule's branch continuation is obtained directly from the source condition VC;
the field read and integer comparison preserve the head state in both branches. -/
theorem suffixMergeForCond_branch_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {regs : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {b : BlockId} {off : Nat} {itBV curBV : BitVec IntKind.i32.bits}
    {Kt Kf : Prop}
    (hv : regs.lookup "v" = some (.ptr b 0, .ptr Libpsl.Contract.vectorTy))
    (hit : regs.lookup "it" = some (.int .i32 itBV, .int .i32))
    (hblk : ∃ blk, m.blocks b = some blk)
    (hlayout : fieldLayout? prog.tags Libpsl.Contract.vectorTy "cur" =
      some (off, .int .i32))
    (hread : Sem.readVal prog.tags m b (Int64.ofInt off) (.int .i32) =
      some (.int .i32 curBV)) :
    vcExprR prog cfg contracts baseEnv
      { regs := regs, stack := stk, mem := m, os := os } [] [] suffixMergeForCond
      (fun value _ _ _ _ => vcBranch value Kt Kf) =
      vcBinary cfg prog.tags m .lt (.int .i32 itBV) (.int .i32)
        (.int .i32 curBV) (.int .i32)
        (fun value _ => vcBranch value Kt Kf) := by
  exact suffixMergeForCond_vc hv hit hblk hlayout hread

/-- Specialize the loop-head branch VC using the actual header invariant; this removes the
abstract field-layout/read premises and supplies the vector's count from `MergeHeader`. -/
theorem suffixMergeForCond_header_branch_vc
    {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {regs : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {h : MergeHeader prog.tags m} {itBV : BitVec IntKind.i32.bits} {Kt Kf : Prop}
    (hv : regs.lookup "v" = some (.ptr h.vector 0, .ptr Libpsl.Contract.vectorTy))
    (hit : regs.lookup "it" = some (.int .i32 itBV, .int .i32)) :
    ∃ curBV : BitVec IntKind.i32.bits,
      0 ≤ curBV.toInt ∧ curBV.toInt.toNat = h.count ∧
      vcExprR prog strictPointerConfig contracts baseEnv
        { regs := regs, stack := stk, mem := m, os := os } [] [] suffixMergeForCond
        (fun value _ _ _ _ => vcBranch value Kt Kf) =
      vcBinary strictPointerConfig prog.tags m .lt (.int .i32 itBV) (.int .i32)
        (.int .i32 curBV) (.int .i32)
        (fun value _ => vcBranch value Kt Kf) := by
  obtain ⟨curBV, hread, hnonneg, hcount⟩ := h.curSignedRead
  rcases h.object with ⟨blk, hblk, _, _, _, _⟩
  refine ⟨curBV, hnonneg, hcount, ?_⟩
  exact suffixMergeForCond_branch_vc hv hit ⟨blk, hblk⟩
    (vectorCurLayout prog.tags) hread

private theorem toIntBmod32 (value : BitVec IntKind.i32.bits) :
    value.toInt.bmod 4294967296 = value.toInt := by
  have h : (BitVec.ofInt IntKind.i32.bits value.toInt).toInt =
      value.toInt.bmod (2 ^ IntKind.i32.bits) :=
    BitVec.toInt_ofInt _
  rw [BitVec.ofInt_toInt] at h
  simpa [IntKind.bits] using h.symm

/-- The signed comparison in `it < v->cur` is exactly the source's natural cursor test when
both promoted `i32` values represent their bounded natural-number cursors. -/
theorem suffixMergeCompare_i32
    (itBV curBV : BitVec IntKind.i32.bits) (it count : Nat)
    (hit : itBV.toInt = it) (hcur : curBV.toInt = count) :
    vcIntBinOp .lt .i32 itBV .i32 curBV =
      (True, .int .i32 (if it < count then 1 else 0), .int .i32) := by
  have hcmp : vcIntBinOp .lt .i32 itBV .i32 curBV =
      (True, .int .i32
        (if itBV.toInt.bmod 4294967296 < curBV.toInt.bmod 4294967296 then 1 else 0),
        .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote,
      IntKind.rank, IntKind.signed, IntKind.bits]
    rfl
  rw [hcmp]
  rw [toIntBmod32 itBV, toIntBmod32 curBV]
  simp [hit, hcur]

theorem erase_suffixMergeAnnotated (tags : C99.TypeEnv) :
    AnnStmt.erase (suffixMergeAnnotated tags) = pslTU_fn_suffix_merge_duplicates.body := by
  unfold suffixMergeAnnotated
  exact erase_annotateCStmt (suffixMergeLoopConfig tags)
    pslTU_fn_suffix_merge_duplicates.body

end Libpsl.Proof.Loader
