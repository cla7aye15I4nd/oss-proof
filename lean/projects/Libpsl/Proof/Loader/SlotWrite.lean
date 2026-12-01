import Libpsl.Contract
import VCGen.Ops
import SepLogic.Scalar

/-! Pointer-array readback and non-aliasing preservation for the merge compaction write. -/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem C99.Proof

def vectorSlotOffset (tags : TypeEnv) (i : Nat) : Int64 :=
  Int64.ofInt (i * sizeofTy tags Libpsl.Contract.entryPtrTy)

private theorem writeVal_pointer_bytes {m m' : Mem} {storage : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {object : BlockId} {objectOff : Int64}
    (hblk : m.blocks storage = some blk)
    (hwrite : Sem.writeVal m storage off (.ptr el) (.ptr object objectOff) = some m') :
    m.writeBytes storage off (Mem.encodePtr object objectOff) = some m' := by
  unfold Sem.writeVal at hwrite
  simp only [CTy.isConst, hblk, CTy.unqual, bind, Option.bind, guard, Pure.pure] at hwrite
  dsimp at hwrite
  have hal : Mem.isAligned blk off 8 = true := by
    cases h : Mem.isAligned blk off 8
    · simp [h] at hwrite
    · rfl
  simpa [hal] using hwrite

/-- A successful pointer write to an array slot reads back the stored pointer. -/
theorem vectorSlot_write_here {tags : TypeEnv} {m m' : Mem} {storage object : BlockId}
    {i : Nat} {blk : Block}
    (hblk : m.blocks storage = some blk)
    (hwrite : Sem.writeVal m storage (vectorSlotOffset tags i)
      Libpsl.Contract.entryPtrTy (.ptr object 0) = some m') :
    Libpsl.Contract.vectorSlot? tags m' (.ptr storage 0) i = some (.ptr object 0) := by
  have hread := C99.Logic.readVal_writeVal_ptr (tags := tags) hblk (by trivial) hwrite
  simpa [Libpsl.Contract.vectorSlot?, vectorSlotOffset,
    Libpsl.Contract.entryPtrTy, C99.Logic.canonVal] using hread

/-- A pointer-array slot disjoint from a successful pointer write reads the same value
before and after the write. The byte-range premise makes aliasing explicit. -/
theorem vectorSlot_write_other {tags : TypeEnv} {m m' : Mem} {storage object : BlockId}
    {writeIndex readIndex : Nat} {blk : Block}
    (hblk : m.blocks storage = some blk)
    (hwrite : Sem.writeVal m storage (vectorSlotOffset tags writeIndex)
      Libpsl.Contract.entryPtrTy (.ptr object 0) = some m')
    (hw0 : 0 ≤ (vectorSlotOffset tags writeIndex).toInt)
    (hr0 : 0 ≤ (vectorSlotOffset tags readIndex).toInt)
    (hdisj : (vectorSlotOffset tags writeIndex).toInt +
        sizeofTy tags Libpsl.Contract.entryPtrTy ≤ (vectorSlotOffset tags readIndex).toInt ∨
      (vectorSlotOffset tags readIndex).toInt + sizeofTy tags Libpsl.Contract.entryPtrTy ≤
        (vectorSlotOffset tags writeIndex).toInt) :
    Libpsl.Contract.vectorSlot? tags m' (.ptr storage 0) readIndex =
      Libpsl.Contract.vectorSlot? tags m (.ptr storage 0) readIndex := by
  have hbytes := writeVal_pointer_bytes hblk hwrite
  have hdisj' :
      (vectorSlotOffset tags writeIndex).toInt + (Mem.encodePtr object 0).length ≤
        (vectorSlotOffset tags readIndex).toInt ∨
      (vectorSlotOffset tags readIndex).toInt + sizeofTy tags Libpsl.Contract.entryPtrTy ≤
        (vectorSlotOffset tags writeIndex).toInt := by
    simpa [Libpsl.Contract.entryPtrTy] using hdisj
  have hread := VCGen.readVal_writeBytes_disjoint hblk hbytes hw0 hr0 hdisj'
  simpa [Libpsl.Contract.vectorSlot?, vectorSlotOffset,
    Libpsl.Contract.entryPtrTy] using hread

/-- Any distinct in-bounds vector index is disjoint from the written pointer slot. -/
theorem vectorSlot_write_other_index {tags : TypeEnv} {m m' : Mem}
    {storage object : BlockId} {writeIndex readIndex : Nat} {blk : Block}
    (hblk : m.blocks storage = some blk)
    (hwrite : Sem.writeVal m storage (vectorSlotOffset tags writeIndex)
      Libpsl.Contract.entryPtrTy (.ptr object 0) = some m')
    (hne : readIndex ≠ writeIndex)
    (hbound : (max writeIndex readIndex + 1) * 8 < ptrDiffLimit) :
    Libpsl.Contract.vectorSlot? tags m' (.ptr storage 0) readIndex =
      Libpsl.Contract.vectorSlot? tags m (.ptr storage 0) readIndex := by
  have hboundW : writeIndex * 8 < 2 ^ 63 := by
    have hlt : writeIndex * 8 < ptrDiffLimit := by omega
    rw [ptrDiffLimit_val] at hlt
    exact hlt
  have hboundR : readIndex * 8 < 2 ^ 63 := by
    have hlt : readIndex * 8 < ptrDiffLimit := by omega
    rw [ptrDiffLimit_val] at hlt
    exact hlt
  have hoffW : (vectorSlotOffset tags writeIndex).toInt = (writeIndex * 8 : Nat) := by
    simpa [vectorSlotOffset, Libpsl.Contract.entryPtrTy] using
      (int64_ofInt_toInt (x := (writeIndex * 8 : Int)) (by omega) (by exact_mod_cast hboundW))
  have hoffR : (vectorSlotOffset tags readIndex).toInt = (readIndex * 8 : Nat) := by
    simpa [vectorSlotOffset, Libpsl.Contract.entryPtrTy] using
      (int64_ofInt_toInt (x := (readIndex * 8 : Int)) (by omega) (by exact_mod_cast hboundR))
  have hw0 : 0 ≤ (vectorSlotOffset tags writeIndex).toInt := by rw [hoffW]; omega
  have hr0 : 0 ≤ (vectorSlotOffset tags readIndex).toInt := by rw [hoffR]; omega
  have hdisj :
      (vectorSlotOffset tags writeIndex).toInt +
          sizeofTy tags Libpsl.Contract.entryPtrTy ≤ (vectorSlotOffset tags readIndex).toInt ∨
        (vectorSlotOffset tags readIndex).toInt +
          sizeofTy tags Libpsl.Contract.entryPtrTy ≤ (vectorSlotOffset tags writeIndex).toInt := by
    rw [hoffW, hoffR]
    have hsz : sizeofTy tags Libpsl.Contract.entryPtrTy = 8 := by
      simp [Libpsl.Contract.entryPtrTy]
    rw [hsz]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · right; omega
    · left; omega
  exact vectorSlot_write_other hblk hwrite hw0 hr0 hdisj

end Libpsl.Proof.Loader
