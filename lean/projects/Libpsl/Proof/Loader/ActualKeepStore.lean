import Libpsl.Proof.Loader.LoopAnnotation

/-! Concrete pointer-array evaluation for the actual keep-arm assignment.

The loop's source assignment is `v->entry[++n] = v->entry[it]`.  These lemmas
connect C pointer indexing to the same byte-addressed slots used by
`MergeCursorState`; the final expression theorem is built on these facts.
-/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem VCGen C99.Proof

/-- Layout of the `entry` pointer in the inline vector struct. -/
theorem vectorEntryFieldLayout (tags : C99.TypeEnv) :
    fieldLayout? tags Libpsl.Contract.vectorTy "entry" =
      some (8, .ptr Libpsl.Contract.entryPtrTy) := by
  simp [fieldLayout?, Libpsl.Contract.vectorTy, Libpsl.Contract.entryPtrTy,
    CTy.unqual, findStructField, sizeofTy, alignofTy, CTy.bitWidth?, memberBit,
    alignUp]

/-- The C subscript `entry[i]` computes the byte offset used by the verified slot model,
provided the pointer difference representation can hold the byte offset. -/
theorem evalPtrAdd_vectorSlot {tags : C99.TypeEnv} {cfg : PointerConfig}
    {m : Mem} {storage : BlockId} {blk : Block} {i : Nat} {idx : Int}
    (hblk : m.blocks storage = some blk)
    (hidx : idx = i)
    (hbound : (i + 1) * 8 ≤ blk.size)
    (_hlimit : i * 8 < ptrDiffLimit) :
    Sem.evalPtrAdd cfg tags m (.ptr storage 0) Libpsl.Contract.entryPtrTy idx =
      some (.ptr storage (vectorSlotOffset tags i)) := by
  have hsize : sizeofTy tags Libpsl.Contract.entryPtrTy = 8 := by
    simp [Libpsl.Contract.entryPtrTy]
  subst idx
  have hb : 0 ≤ (i : Int) * 8 ∧ (i : Int) * 8 ≤ (blk.size : Int) := by omega
  by_cases hzero : i = 0
  · subst i
    by_cases hallow : cfg.allowAddZeroAny
    · simp [Sem.evalPtrAdd, hsize, vectorSlotOffset, hallow]
    · simp [Sem.evalPtrAdd, hblk, hsize, vectorSlotOffset, hallow, PtrOrigin.covers]
  · have hmax : max (1 : Int) 8 = 8 := by omega
    simp [Sem.evalPtrAdd, hblk, hsize, vectorSlotOffset, Int64.ofInt, hzero, hmax, hb, PtrOrigin.covers]

/-- A `vectorSlot?` fact is exactly a successful `Sem.readVal` at the byte offset
computed by C pointer indexing. -/
theorem vectorSlot_readVal {tags : C99.TypeEnv} {m : Mem} {storage : BlockId}
    {i : Nat} {value : Val}
    (hslot : Libpsl.Contract.vectorSlot? tags m (.ptr storage 0) i = some value) :
    Sem.readVal tags m storage (vectorSlotOffset tags i) Libpsl.Contract.entryPtrTy =
      some value := by
  simpa [Libpsl.Contract.vectorSlot?, vectorSlotOffset] using hslot

/-- Under the actual loop guard, the next retained slot `n+1` and its full pointer
width fit in the vector's allocated byte array. -/
theorem MergePrefix.keepDestinationBounds {tags : C99.TypeEnv} {m : Mem}
    {h : MergeHeader tags m} {original : List MergeEntry}
    (a : MergePrefix tags m h original) (hcap : h.count ≤ h.capacity)
    (hguard : a.it < h.count) :
    ∃ blk, m.blocks h.storage = some blk ∧ (a.n + 2) * 8 ≤ blk.size := by
  rcases h.array with ⟨blk, hblk, hkind, hperm, hbounds⟩
  have hsize : h.capacity * 8 ≤ blk.size := by
    simpa [Mem.inBounds, Libpsl.Contract.entryPtrTy] using hbounds
  have hindex : a.n + 2 ≤ h.capacity := by
    have hnit := a.n_lt_it
    omega
  exact ⟨blk, hblk, by omega⟩

/-- The concrete pointer-byte read and its heap-frame bounds satisfy VCGen's heap-read
predicate for a pointer-valued lvalue. -/
theorem vcReadHeapPlace_ptr_of_readVal
    {prog : Prog} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64}
    {el : CTy} {blk : Block} {v : Val}
    {K : Val → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hblk : s.mem.blocks b = some blk)
    (hread : Sem.readVal prog.tags s.mem b off (.ptr el) = some v)
    (hframe : ∀ p ∈ mh, p.1 ≠ b ∨
      p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨
      off.toInt + (sizeofTy prog.tags (.ptr el) : Int) ≤ p.2.1.toInt)
    (hK : K v s mv mh) :
    vcReadHeapPlace prog s mv mh b off (.ptr el)
      (fun rv _ s' mv' mh' => K rv s' mv' mh') := by
  unfold vcReadHeapPlace
  simp only [CTy.unqual]
  refine ⟨by simp [isNonAggRvalTy, CTy.unqual], ⟨blk, hblk⟩, hframe, ?_⟩
  simp [hread, hK]

/-- Finish the actual pointer-array assignment once the source-derived destination address
and pointer load have been evaluated. The post-state is the concrete `Sem.writeVal` result. -/
theorem suffixMergePointerStore_finish
    {prog : Prog} {cfg : PointerConfig} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {storage object : BlockId} {off : Int64} {blk : Block} {m' : Mem} {K}
    (hblk : s.mem.blocks storage = some blk)
    (hframe : ∀ p ∈ mh, p.1 ≠ storage ∨
      p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨
      off.toInt + (sizeofTy prog.tags Libpsl.Contract.entryPtrTy : Int) ≤ p.2.1.toInt)
    (hwrite : Sem.writeVal s.mem storage off Libpsl.Contract.entryPtrTy
      (.ptr object 0) = some m')
    (hK : K (.ptr object 0) Libpsl.Contract.entryPtrTy
      { s with mem := m' } mv
      ((storage, off, sizeofTy prog.tags Libpsl.Contract.entryPtrTy) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh storage off Libpsl.Contract.entryPtrTy
      (.ptr object 0) Libpsl.Contract.entryPtrTy K := by
  unfold vcAssignPlaceFinish
  simp only [Sem.assignOpToBin?]
  refine ⟨⟨blk, hblk⟩, hframe, ?_⟩
  simp only [vcCast, vcPureCast?, Libpsl.Contract.entryPtrTy, Libpsl.Contract.entryTy,
    CTy.unqual, CTy.isVoid, CTy.intKind?]
  constructor
  · simp [ValScalarTyped, CTy.unqual, Val.ptrOrigin]
  · change (match Sem.writeVal s.mem storage off Libpsl.Contract.entryPtrTy
        (.ptr object 0) with
      | some mem' => K (.ptr object 0) Libpsl.Contract.entryPtrTy
          { s with mem := mem' } mv
          ((storage, off, sizeofTy prog.tags Libpsl.Contract.entryPtrTy) :: mh)
      | none => False)
    rw [hwrite]
    exact hK

end Libpsl.Proof.Loader
