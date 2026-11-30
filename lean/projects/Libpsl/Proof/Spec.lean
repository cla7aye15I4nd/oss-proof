import Libpsl.Proof.Basic

/-!
# Shared Definitions of the libpsl Proof (`Libpsl.Proof.Spec`)

- Byte access: in-bounds pointer arithmetic on a one-byte element type (`evalPtrAdd_byte`) and
  reads of an initialised byte as `char` / `unsigned char` (`readVal_byte`).
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec

/-! ## 1. Bytes -/

/-- In-bounds pointer arithmetic on a one-byte element type. -/
theorem evalPtrAdd_byte {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {idx : Int} (hsz : sizeofTy tags el = 1) (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr b off) el idx = some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz' : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz]; rfl
  unfold evalPtrAdd
  by_cases h0 : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, Int.add_zero, Int64.ofInt_toInt]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hb, hsz', Int.mul_one, bind, Option.bind]
    simp only [hlo, hhi, decide_true, Bool.and_self, guard, ↓reduceIte, pure, Pure.pure]

theorem sizeofTy_const_byte (tags : TypeEnv) (k : IntKind) (hk : k.bytes = 1) :
    sizeofTy tags (CTy.int k).const_ = 1 := by
  rw [← sizeofTy_unqual]
  simp only [CTy.unqual, sizeofTy_int, hk]

/-- Reading an initialised byte as a one-byte integer type. -/
theorem readVal_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {el : CTy} {k : IntKind} (hel : el.unqual = .int k) (hk : k.bytes = 1) (ha : k.align = 1)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hlt : off.toInt < blk.size)
    (hbyte : ∃ u, blk.bytes off.toInt.toNat = .byte u) :
    ∃ bv, Sem.readVal tags m b off el = some (.int k bv) := by
  have heq : Sem.readVal tags m b off el = Sem.readVal tags m b off (.int k) := by
    unfold Sem.readVal; rw [hel]; rfl
  rw [heq]
  refine readVal_int_of_bytes tags hb (by rw [ha]; exact isAligned_one h0)
    (by rw [inBounds_iff, hk]; omega) ?_
  intro i hi
  rw [hk] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using hbyte

end Libpsl.Proof
