import Zlib.Proof.Inflate.Main.Inv

/-!
# `Zlib.Proof.InflateMainLenInvLow` — G41: code tables across a disjoint write (leaf)

* `ln_ctv_of_mut_disjoint`: a `CodeTableValid` table whose `4 * count` bytes lie entirely below
  `lo` or at / above `hi` of a `MemMutRange m m' b lo hi` write (or in another block) is preserved.
* `ln_ctv_codes_of_mut`: the same for a table inside the state's `codes` array
  (`.ptr st (1384 + 4 * off)`, `off + count ≤ 1732`, i.e. ending at or before `sane` at 8312)
  under any write in `[8312, …)` of the state block (`sane`, `back`, `was`), or in `[…, 1384)`.

The `codes` confinement `off + count ≤ 1732` is NOT provided by `InflateStateInv` today (gap G42):
its tables clause only gives `lcount ≤ 1332` for `lencode = codes` (so `lencode` ends at
`1384 + 4 * 1332 = 6712 ≤ 8312`) and, for `distcode`, `dcode = .ptr st (1384 + 4 * doff)` with
`doff ≤ 1732` and `CodeTableValid … dcount` (whose `inBounds` only bounds the end by the block size
`≥ 8328`).  A write of `back` / `was` therefore needs `doff + dcount ≤ 1732` added to the invariant.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ln_ctv_of_mut_disjoint {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi : Nat}
    {p : Val} {root count : Nat} {isDist : Bool}
    (hmut : MemMutRange m m' b lo hi)
    (hdisj : ∀ off, p = .ptr b off → (hi : Int) ≤ off.toInt ∨ off.toInt + 4 * (count : Int) ≤ lo)
    (h : CodeTableValid tags m p root count isDist) :
    CodeTableValid tags m' p root count isDist := by
  rcases h with ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩
  by_cases hbb : b' = b
  · subst hbb
    have hd' := hdisj off rfl
    obtain ⟨blk', hb', ⟨ms, ma, _, _, mba⟩, _⟩ := hmut.2.2 blk hb
    have hsz := blk.sizeLt
    rw [ptrDiffLimit_val] at hsz
    obtain ⟨hoff0, hoffsz⟩ := inBounds_iff.mp hin
    refine ⟨h1, h2, h3, h4, b', off, blk', rfl, hb', ?_, ?_, fun i hi => ?_⟩
    · rw [inBounds_iff, ms]; exact ⟨hoff0, hoffsz⟩
    · simpa [Mem.isAligned, mba] using hal
    · rcases hslots i hi with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
      have hl : ∀ k : Nat, k ≤ 2 →
          (Int64.ofInt (off.toInt + 4 * (i : Int) + k)).toInt = off.toInt + 4 * i + k :=
        fun k _ => int64_ofInt_toInt (by omega) (by omega)
      have hl0 : (Int64.ofInt (off.toInt + 4 * (i : Int))).toInt = off.toInt + 4 * i :=
        int64_ofInt_toInt (by omega) (by omega)
      have hl1 := hl 1 (by omega)
      have hl2 := hl 2 (by omega)
      push_cast at hl1 hl2
      refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl0]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r0
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl1]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r1
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl2]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r2
  · exact CodeTableValid.congr_block rfl (hmut.2.1 b' hbb)
      ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩

/-- A table inside `codes` survives a write of the state block outside `[1384, 8312)`. -/
theorem ln_ctv_codes_of_mut {tags : TypeEnv} {m m' : Mem} {st : BlockId} {lo hi : Nat}
    {doff root count : Nat} {isDist : Bool}
    (hmut : MemMutRange m m' st lo hi) (hrange : hi ≤ 1384 ∨ 8312 ≤ lo)
    (hin : doff + count ≤ 1732)
    (h : CodeTableValid tags m (.ptr st (Int64.ofNat (1384 + 4 * doff))) root count isDist) :
    CodeTableValid tags m' (.ptr st (Int64.ofNat (1384 + 4 * doff))) root count isDist := by
  refine ln_ctv_of_mut_disjoint hmut (fun off hp => ?_) h
  cases hp
  have ho : (Int64.ofNat (1384 + 4 * doff)).toInt = ((1384 + 4 * doff : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  rw [ho]
  omega

end Zlib.Proof.InflateMain.Len
