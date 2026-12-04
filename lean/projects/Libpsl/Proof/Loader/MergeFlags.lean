import Libpsl.Proof.Loader.Slots
import SepLogic.Rules
import VCGen.Ops

/-! The duplicate branch's compound assignment to the retained entry's flags. -/

namespace Libpsl.Proof.Loader

open Machine C99 C99.Sem C99.Proof C99.Logic

theorem entryFlagsLayout (tags : TypeEnv) :
    fieldLayout? tags Libpsl.Contract.entryTy "flags" = some (139, .int .u8) := by
  simp [fieldLayout?, Libpsl.Contract.entryTy, CTy.unqual, findStructField, sizeofTy, sizeofAux,
    alignofTy, alignofAux, CTy.bitWidth?, memberBit, alignUp,
    IntKind.align, IntKind.bytes, IntKind.bits]

private theorem entrySize (tags : TypeEnv) : sizeofTy tags Libpsl.Contract.entryTy = 144 := by
  simp [Libpsl.Contract.entryTy, sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

private theorem byteOrCast (m : Mem) (a b : BitVec 8) :
    castVal m (.int .u8) (.int .i32 ((BitVec.ofNat 32 a.toNat) ||| (BitVec.ofNat 32 b.toNat))) =
      some (.int .u8 (a ||| b)) := by
  change some (Val.int .u8 (((BitVec.ofNat 32 a.toNat) ||| (BitVec.ofNat 32 b.toNat)).signExtend 8)) = _
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide : 8 ≤ 32), BitVec.setWidth_or,
    BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 32), BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 32)]
  simp

/-- The real C compound-assignment step promotes both flags to signed int, combines them,
and narrows the result back into its one-byte field. Only the retained allocation must be writable. -/
theorem mergeFlags_store {p : Prog} {cfg : PointerConfig} {m : Mem} {env : Env}
    {left right : MergeEntry} {fs : List ExprFrame} {mods : ModSet}
    (ll : left.Live p.tags m) (rr : right.Live p.tags m)
    (writable : ∀ blk, m.blocks left.object = some blk → blk.perm = .rw)
    (clean : mods.conflicts left.object 139 1 = false) :
    readVal p.tags m right.object 139 (.int .u8) = some (.int .u8 right.flags) ∧
    ∃ m', writeVal m left.object 139 (.int .u8) (.int .u8 (left.flags ||| right.flags)) = some m' ∧
      stepExprPure p cfg env m mods
      (.ret (.rval (.int .u8 right.flags) (.int .u8)) (.assignRhsF .orEq left.object 139 (.int .u8) :: fs)) =
      some (.ret (.rval (.int .u8 (left.flags ||| right.flags)) (.int .u8)) fs, m',
        ⟨left.object, 139, 1⟩ :: mods) ∧
      readVal p.tags m' left.object 139 (.int .u8) = some (.int .u8 (left.flags ||| right.flags)) ∧
      ∀ b, b ≠ left.object → m'.blocks b = m.blocks b := by
  have flagRead (r : MergeEntry) (hr : r.Live p.tags m) :
      readVal p.tags m r.object 139 (.int .u8) = some (.int .u8 r.flags) := by
    have h := hr.2.2.2.2.2.1
    simpa [Libpsl.Contract.field?, entryFlagsLayout] using h
  refine ⟨flagRead right rr, ?_⟩
  rcases ll.1 with ⟨_, blk, he, hb, _, hin, _⟩
  cases he
  have bound := inBounds_iff.mp hin
  rw [entrySize] at bound
  have al : Mem.isAligned blk 139 1 = true := by simp [Mem.isAligned, Nat.mod_one]
  have range : Mem.inBounds blk 139 1 = true := by
    apply inBounds_iff.mpr
    have hs : 144 ≤ blk.size := by simpa using bound.2
    exact ⟨by decide, by change 139 + 1 ≤ blk.size; omega⟩
  let z := left.flags ||| right.flags
  obtain ⟨m', hw⟩ := writeVal_int_some (off := 139) (ty := .int .u8) (k := .u8)
    (v := .int .u8 z) rfl rfl hb (writable _ hb) al range rfl
  refine ⟨m', hw, ?_, readVal_writeVal_same_int _ hb hw, fun b hne => writeVal_blocks_ne hw hne⟩
  have hop : applyBinary cfg p.tags m .bitOr (.int .u8 left.flags) (.int .u8)
      (.int .u8 right.flags) (.int .u8) = some (.int .i32
      ((BitVec.ofNat 32 left.flags.toNat) ||| (BitVec.ofNat 32 right.flags.toNat)), .int .i32) := by
    change some (Val.int .i32 ((BitVec.ofInt 32 (left.flags.toNat : Int)) |||
      (BitVec.ofInt 32 (right.flags.toNat : Int))), CTy.int .i32) = _
    simp
  have hsize : sizeofTy p.tags (.int .u8) = 1 := sizeofTy_int _ _
  have hplace := writePlace_scalar (tags := p.tags) (vty := CTy.int .u8) (show scalarKind? (.int .u8) = some (.int .u8) by rfl)
    (byteOrCast m left.flags right.flags) hw
  unfold stepExprPure
  simp only [assignOpToBin?, hsize, clean, flagRead left ll, hop, Bool.not_false, guard_true, hplace, bind, Option.bind, pure, Pure.pure]


private theorem entryLayoutBeforeFlags (tags : TypeEnv) :
    fieldLayout? tags Libpsl.Contract.entryTy "label" = some (128, .ptr (.const_ (.int .i8))) ∧
    fieldLayout? tags Libpsl.Contract.entryTy "length" = some (136, .int .u16) ∧
    fieldLayout? tags Libpsl.Contract.entryTy "nlabels" = some (138, .int .u8) := by
  simp [fieldLayout?, Libpsl.Contract.entryTy, CTy.unqual, findStructField, sizeofTy, sizeofAux,
    alignofTy, alignofAux, CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

/-- Updating the retained flag byte preserves the inline label and each adjacent scalar field. -/
theorem MergeEntry.live_after_flag_write {tags : TypeEnv} {m m' : Mem} {r : MergeEntry} {z : BitVec 8}
    (live : r.Live tags m) (hw : writeVal m r.object 139 (.int .u8) (.int .u8 z) = some m') :
    ({r with flags := z} : MergeEntry).Live tags m' := by
  obtain ⟨obj, lbl, fld, len, count, _, readable⟩ := live
  obtain ⟨_, blk, he, hb, kind, bounds, aligned⟩ := obj
  cases he
  have hal : Mem.isAligned blk 139 1 = true := by simp [Mem.isAligned, Nat.mod_one]
  obtain ⟨byte, store⟩ : ∃ byte, m.writeBytes r.object 139 [.byte byte] = some m' := by
    unfold writeVal at hw
    simp only [CTy.unqual, CTy.isConst, CTy.intKind?, Bool.not_false, guard_true,
      hb, show IntKind.u8.align = 1 by rfl, hal, valAsInt?, bind, Option.bind] at hw
    exact ⟨_, hw⟩
  have newBlock := writeBytes_blocks_eq hb store
  have preserved (name : String) (off : Nat) (ty : CTy)
      (layout : fieldLayout? tags Libpsl.Contract.entryTy name = some (off, ty))
      (offset : (Int64.ofInt off).toInt = (off : Int))
      (bounds : off + sizeofTy tags ty ≤ 139) :
      Libpsl.Contract.field? tags m' (.ptr r.object 0) Libpsl.Contract.entryTy name =
      Libpsl.Contract.field? tags m (.ptr r.object 0) Libpsl.Contract.entryTy name := by
    have eq := VCGen.readVal_writeBytes_disjoint (tags := tags) (o2 := Int64.ofInt off)
      (ty2 := ty) hb store (by decide) (by rw [offset]; omega)
      (Or.inr (by rw [offset]; change (off : Int) + (sizeofTy tags ty : Int) ≤ 139; omega))
    simpa [Libpsl.Contract.field?, layout] using eq
  obtain ⟨labelLayout, lengthLayout, countLayout⟩ := entryLayoutBeforeFlags tags
  have plabel := preserved "label" 128 _ labelLayout (by decide)
    (by rw [sizeofTy_ptr]; decide)
  have plen := preserved "length" 136 _ lengthLayout (by decide)
    (by rw [sizeofTy_int]; decide)
  have pcount := preserved "nlabels" 138 _ countLayout (by decide)
    (by rw [sizeofTy_int]; decide)
  refine ⟨⟨_, _, rfl, newBlock, kind, bounds, aligned⟩, lbl, plabel.trans fld,
    ?_, ?_, ?_, ?_⟩
  · simpa only [Libpsl.Contract.natField?, plen] using len
  · simpa only [Libpsl.Contract.natField?, pcount] using count
  · simpa [Libpsl.Contract.field?, entryFlagsLayout] using readVal_writeVal_same_int tags hb hw
  · obtain ⟨b, off, old, origin, heq, block, inBound, cover, bytes⟩ := readable
    rw [heq] at lbl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj lbl : (b, off) = (r.object, 0)).symm
    obtain rfl := Option.some.inj (block.symm.trans hb)
    refine ⟨r.object, 0, _, origin, heq, newBlock, inBound, cover, ?_⟩
    intro i hi
    have oldByte := bytes i hi
    simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add] at oldByte ⊢
    change ∃ v, (if 139 ≤ i ∧ i < 140 then
      [MemByte.byte byte][i - 139]?.getD .undef else old.bytes i) = .byte v
    by_cases pos : i = 139
    · subst i
      exact ⟨byte, rfl⟩
    · simp only [ite_eq_right (show ¬ (139 ≤ i ∧ i < 140) by omega)]
      exact oldByte


/-- The loop's ghost record changes just the retained allocation's flags. -/
def MergeEntry.flagsAt (target : BlockId) (z : BitVec 8) (e : MergeEntry) : MergeEntry :=
  if e.object = target then {e with flags := z} else e

@[simp] theorem MergeEntry.flagsAt_object (target : BlockId) (z : BitVec 8) (e : MergeEntry) :
    (MergeEntry.flagsAt target z e).object = e.object := by
  unfold MergeEntry.flagsAt
  split <;> rfl

theorem MergeCursorState.afterFlagWrite {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {kept pending : List MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept pending it) {target : BlockId} {z : BitVec 8}
    (hw : writeVal m target 139 (.int .u8) (.int .u8 z) = some m')
    (hvec : h.vector ≠ target) (hstorage : h.storage ≠ target) :
    ∃ h' : MergeHeader tags m', h'.vector = h.vector ∧ h'.storage = h.storage ∧
      h'.capacity = h.capacity ∧ h'.count = h.count ∧ MergeCursorState tags m' h'
        (kept.map (MergeEntry.flagsAt target z)) (pending.map (MergeEntry.flagsAt target z)) it := by
  let update := MergeEntry.flagsAt target z
  let h' := h.of_blocks_eq (writeVal_blocks_ne hw hvec) (writeVal_blocks_ne hw hstorage)
  have live (e : MergeEntry) (old : e.Live tags m) : (update e).Live tags m' := by
    by_cases he : e.object = target
    · simp only [update, MergeEntry.flagsAt, he, ↓reduceIte]
      simpa only [he] using MergeEntry.live_after_flag_write old (he.symm ▸ hw)
    · simp only [update, MergeEntry.flagsAt, he, ↓reduceIte]
      exact MergeEntry.live_of_blocks_eq old (writeVal_blocks_ne hw he)
  have slots (i : Nat) :
      Libpsl.Contract.vectorSlot? tags m' (.ptr h'.storage 0) i =
      Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) i := by
    unfold Libpsl.Contract.vectorSlot?
    exact readVal_blocks_eq (writeVal_blocks_ne hw hstorage)
  refine ⟨h', rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨by simpa using s.separated, by simpa [h', MergeHeader.of_blocks_eq] using s.span,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [slots]
    simpa using s.keptSlot i (by simpa using hi)
  · intro j hj
    rw [slots]
    simpa using s.pendingSlot j (by simpa using hj)
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact live x (s.keptLive _ hx)
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact live x (s.pendingLive _ hx)
  · simpa [List.map_append, List.map_map, Function.comp_def] using s.distinctLive

end Libpsl.Proof.Loader
