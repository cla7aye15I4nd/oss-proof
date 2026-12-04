import Zlib.Proof.Deflate.Api.Copy.Copy2

/-!
# `deflateCopy`: field reads of the copied `deflate_state` block (`Zlib.Proof.DeflateApiCopyRead`)

After `zmemcpy(ds, ss, sizeof(deflate_state))` the block `ds` has the same bytes as `ss` on
`[0, 5968)`. `readVal_cross_block` transports any non-array typed read between two blocks agreeing
on the read bytes (both 8-aligned); `readField?_cross_internal` is the `internal_state` field version.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem isAligned_cross {blk1 blk2 : Block} {off : Int64} {al : Nat}
    (h1 : blk1.baseAddr.toNat % 8 = 0) (h2 : blk2.baseAddr.toNat % 8 = 0) (hal : al ∣ 8) :
    Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := by
  have hd1 : blk1.baseAddr.toNat % al = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero h1))
  have hd2 : blk2.baseAddr.toNat % al = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero h2))
  have e1 : (blk1.baseAddr.toNat + off.toInt.toNat) % al = off.toInt.toNat % al := by
    rw [Nat.add_mod, hd1, Nat.zero_add, Nat.mod_mod]
  have e2 : (blk2.baseAddr.toNat + off.toInt.toNat) % al = off.toInt.toNat % al := by
    rw [Nat.add_mod, hd2, Nat.zero_add, Nat.mod_mod]
  unfold Mem.isAligned
  rw [e1, e2]

theorem intKind_align_dvd8 (k : IntKind) : k.align ∣ 8 := by cases k <;> decide

theorem readVal_cross_block {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId}
    {blk1 blk2 : Block} {off : Int64} {ty : CTy}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hba1 : blk1.baseAddr.toNat % 8 = 0) (hba2 : blk2.baseAddr.toNat % 8 = 0)
    (hoff : 0 ≤ off.toInt)
    (hfit1 : off.toInt.toNat + sizeofTy tags ty ≤ blk1.size)
    (hfit2 : off.toInt.toNat + sizeofTy tags ty ≤ blk2.size)
    (hna : ∀ e n, ty.unqual ≠ .array e n)
    (hbytes : ∀ i < sizeofTy tags ty,
      blk2.bytes (off.toInt.toNat + i) = blk1.bytes (off.toInt.toNat + i)) :
    Sem.readVal tags m2 b2 off ty = Sem.readVal tags m1 b1 off ty := by
  have hrb : ∀ len, len ≤ sizeofTy tags ty →
      m2.readBytes b2 off len = m1.readBytes b1 off len := by
    intro len hlen
    unfold Mem.readBytes
    rw [hb1, hb2]
    dsimp only [bind, Option.bind]
    have hi1 : Mem.inBounds blk1 off len = true := inBounds_iff.mpr ⟨hoff, by omega⟩
    have hi2 : Mem.inBounds blk2 off len = true := inBounds_iff.mpr ⟨hoff, by omega⟩
    rw [hi1, hi2]
    simp only [guard_true, pure, Pure.pure, Option.some.injEq]
    apply List.map_congr_left
    intro i hi
    exact hbytes i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlen)
  have hal8 := isAligned_cross (off := off) (al := 8) hba1 hba2 (Nat.dvd_refl 8)
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, isAligned_cross (off := off) hba1 hba2 (intKind_align_dvd8 k),
      bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | ptr _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal8, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | array e n => exact absurd hu (hna e n)
  | enumTy _ isU =>
    cases isU <;>
    · simp only [CTy.unqual, CTy.intKind?, hb1, hb2, ↓reduceIte, Bool.false_eq_true,
        isAligned_cross (off := off) hba1 hba2 (intKind_align_dvd8 .u32),
        isAligned_cross (off := off) hba1 hba2 (intKind_align_dvd8 .i32), bind, Option.bind]
      congr 2; funext _
      rw [hrb _ (by rw [← sizeofTy_unqual, hu, sizeofTy_enum_intKind]; exact Nat.le_refl _)]
  | fnPtr _ _ _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb1, hb2, hal8, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | bitField base w sh =>
    have hle : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hle]
  | vaList =>
    have hle : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have e := sizeofTy_unqual tags ty
    rw [hu] at e
    dsimp only
    rw [hrb _ (by omega)]
  | bool =>
    have hle : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hle]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hle : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb1, hb2, isAligned_cross (off := off) hba1 hba2 (intKind_align_dvd8 ik), bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hle]
  | _ => rfl

/-- `internal_state` field reads at the copy equal those at the original (non-array fields). -/
theorem readField?_cross_internal {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId}
    {blk1 blk2 : Block} {fld : String} {fd : FieldDesc}
    (hok : StructLayoutOK tags internalStateSchema)
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hba1 : blk1.baseAddr.toNat % 8 = 0) (hba2 : blk2.baseAddr.toNat % 8 = 0)
    (hsz1 : 5968 ≤ blk1.size) (hsz2 : 5968 ≤ blk2.size)
    (hbytes : ∀ i < 5968, blk2.bytes i = blk1.bytes i)
    (hf : internalStateSchema.field? fld = some fd)
    (hna : ∀ e n, fd.ty.unqual ≠ .array e n) :
    readField? tags m2 (.ptr b2 0) "internal_state" fld = readField? tags m1 (.ptr b1 0) "internal_state" fld := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome fd hmem
  rw [hname] at hfl
  have hsz_fd := (hok.fieldSizesAligns fd hmem).1
  have hle_fd := (hok.fieldMeta hmem).2.1
  have hle' : fd.off + fd.sz ≤ 5968 := hle_fd
  have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
    exact int64_ofInt_toInt (by omega) (by omega)
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  refine readVal_cross_block hb1 hb2 hba1 hba2 (by rw [hoff_eq]; omega) ?_ ?_ hna ?_
  · rw [hoff_eq, hsz_fd]; simp only [Int.toNat_natCast]; omega
  · rw [hoff_eq, hsz_fd]; simp only [Int.toNat_natCast]; omega
  · intro i hi; rw [hsz_fd] at hi; rw [hoff_eq]; simp only [Int.toNat_natCast]; exact hbytes _ (by omega)

end Zlib.Proof.DeflateApi
