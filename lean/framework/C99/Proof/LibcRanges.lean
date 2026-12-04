import C99.Proof.Mem

/-! Bounds of byte searches and external accesses to subobjects. -/

namespace C99.Proof

open Machine

private theorem memchrScan_inv (b : BlockId) (off : Int64) (target : UInt8) (n : Nat)
    (blk : Block) (start : Nat) :
    ∀ k i ret, n - i = k → i ≤ n → start + i ≤ blk.size →
      Libc.memchrStep.go b off target n blk start i = some ret →
      (ret = .null ∧ start + n ≤ blk.size) ∨
        ∃ j < n, start + j < blk.size ∧ ret = .ptr b (Int64.ofInt (off.toInt + j)) ∧
          blk.bytes (start + j) = .byte target := by
  intro k
  induction k with
  | zero =>
    intro i ret hk hi hb h
    have he : i = n := by omega
    subst i
    rw [Libc.memchrStep.go] at h
    left
    constructor
    · simpa using h.symm
    · exact hb
  | succ k ih =>
    intro i ret hk _ _ h
    have hlt : i < n := by omega
    rw [Libc.memchrStep.go] at h
    simp only [hlt, ↓reduceDIte] at h
    by_cases hin : start + i < blk.size
    · simp only [hin, ↓reduceIte] at h
      cases he : blk.bytes (start + i) with
      | byte u =>
        simp only [he] at h
        by_cases hm : u = target
        · subst u
          simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at h
          exact .inr ⟨i, hlt, hin, h.symm, he⟩
        · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (i + 1) ret (by omega) (by omega) (by omega) h
      | _ => simp [he] at h
    · simp [hin] at h

/-- A successful search inspects at most the bytes up to and including its first match.
The request itself is representable as a C size_t, even if it exceeds the allocation. -/
theorem memchrStep_spec {m : Mem} {b : BlockId} {off : Int64} {target : UInt8} {n : Nat}
    {ret : Val} (h : Libc.memchrStep m b off target n = some ret) :
    ∃ blk, m.blocks b = some blk ∧ Mem.inBounds blk off (Libc.memchrReadSize off n ret) = true ∧
      n < 2 ^ 64 ∧ (ret = .null ∨ ∃ j < n, ret = .ptr b (Int64.ofInt (off.toInt + j)) ∧
        blk.bytes (off.toInt.toNat + j) = .byte target) := by
  unfold Libc.memchrStep at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    by_cases hg : (n < 2 ^ 64 && 0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true
    · simp only [hb, bind, Option.bind, hg, guard, pure, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hn, hoff⟩, hstart⟩ := hg
      rcases memchrScan_inv b off target n blk off.toInt.toNat n 0 ret (by omega) (by omega)
        (by simpa using hstart) h with ⟨rfl, hfull⟩ | ⟨j, hj, hphys, rfl, hbyte⟩
      · exact ⟨blk, rfl, inBounds_iff.mpr ⟨hoff, hfull⟩, hn, .inl rfl⟩
      · have hlimit := blk.sizeLt
        unfold ptrDiffLimit at hlimit
        have hround : (Int64.ofInt (off.toInt + (j : Int))).toInt = off.toInt + j :=
          int64_ofInt_toInt (by omega) (by omega)
        refine ⟨blk, rfl, inBounds_iff.mpr ⟨hoff, ?_⟩, hn, .inr ⟨j, hj, rfl, hbyte⟩⟩
        simp only [Libc.memchrReadSize, hround]
        omega
    · have hf := Bool.eq_false_iff.mpr hg
      simp only [hb, bind, Option.bind, hf, guard, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- A concrete, fully accessible range always yields a search result. -/
theorem memchrStep_eq_some_of_concrete {m : Mem} {b : BlockId} {off : Int64} {target : UInt8} {n : Nat}
    {blk : Block} (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off n = true)
    (hconc : ∀ i < n, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte) :
    ∃ ret, Libc.memchrStep m b off target n = some ret := by
  obtain ⟨h0, hsize⟩ := inBounds_iff.mp hin
  have hlimit := blk.sizeLt
  unfold ptrDiffLimit at hlimit
  have hguard : (n < 2 ^ 64 && 0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold Libc.memchrStep
  simp only [hb, bind, Option.bind, hguard, guard, pure, ↓reduceIte]
  suffices ∀ k i, n - i = k → ∃ ret, Libc.memchrStep.go b off target n blk off.toInt.toNat i = some ret by
    exact this n 0 (Nat.sub_zero n)
  intro k
  induction k with
  | zero =>
    intro i hi
    have hge : ¬ i < n := by omega
    exact ⟨.null, by rw [Libc.memchrStep.go]; simp [hge]⟩
  | succ k ih =>
    intro i hi
    have hlt : i < n := by omega
    have hphys : off.toInt.toNat + i < blk.size := by omega
    obtain ⟨byte, hbyte⟩ := hconc i hlt
    rw [Libc.memchrStep.go]
    simp only [hlt, ↓reduceDIte, hphys, ↓reduceIte, hbyte]
    by_cases he : byte = target
    · subst byte
      exact ⟨.ptr b (Int64.ofInt (off.toInt + i)), by simp only [BEq.rfl, ↓reduceIte]⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

end C99.Proof

namespace C99.Proof.LibcRanges

open Machine Machine.Libc

private def src : Option PtrOrigin := some ⟨0, 8, [(0, some "src")]⟩
private def dst : Option PtrOrigin := some ⟨8, 16, [(8, some "dst")]⟩
private def pointee : Option PtrOrigin := some ⟨16, 18, [(16, some "target")]⟩
private def encoded := Mem.encodePtr 0 16 pointee
private def os : OSState := ⟨0, none, none⟩

private def mem : Mem := (Mem.empty.alloc 24 1 .rw .heap 0
  (fun i => if i < 8 then encoded[i]?.getD .undef else .byte (if i = 23 then 66 else 65))
  (by decide) (by decide) (by decide)).2
private def copied : Mem := (mem.writeBytes 0 8 encoded).getD mem
private def copyArgs : List Val := [.ptr 0 8 dst, .ptr 0 0 src, .int .u64 8]

/-- The result identifies the destination subobject, and the pointer stored there retains
the origin of the object it points into. -/
theorem copy_ptr_origins :
    ExtStep "memcpy" copyArgs mem os (.ok (.ptr 0 8 dst) copied os) ∧
    ExtStep "memmove" copyArgs mem os (.ok (.ptr 0 8 dst) copied os) ∧
    ((copied.readBytes 0 8 8).bind Mem.decodePtr) = some (.ptr 0 16 pointee) :=
  ⟨.memcpy_ok 0 0 8 0 8 encoded mem copied os rfl rfl rfl dst src rfl rfl,
   .memmove_ok 0 0 8 0 8 encoded mem copied os rfl rfl dst src rfl rfl, rfl⟩

/-- Zero bytes at the one-past address leave the destination pointer's origin intact. -/
theorem memmove_zero_one_past :
    ExtStep "memmove" [.ptr 0 16 dst, .ptr 0 8 src, .int .u64 0] mem os
      (.ok (.ptr 0 16 dst) ((mem.writeBytes 0 16 []).getD mem) os) :=
  .memmove_ok 0 0 16 8 0 [] _ _ _ rfl rfl dst src rfl rfl

/-- A search can stop on the last in-range byte. The returned pointer still has that range. -/
theorem memchr_last_byte :
    ExtStep "memchr" [.ptr 0 15 dst, .int .i32 65, .int .u64 4] mem os
      (.ok (.ptr 0 15 dst) mem os) :=
  .memchr_ok 0 15 65 4 (.ptr 0 15) mem os (by
    unfold memchrStep
    change memchrStep.go 0 15 65 4 ((mem.blocks 0).get (by decide)) 15 0 = some (.ptr 0 15)
    rw [memchrStep.go]
    rfl) dst rfl

private def tailOrigin : Option PtrOrigin := some ⟨22, 24, [(22, some "tail")]⟩

/-- The second byte is the last byte of both the member and the allocation. -/
theorem memchr_early_at_allocation_end :
    ExtStep "memchr" [.ptr 0 22 tailOrigin, .int .i32 66, .int .u64 (-1)] mem os
      (.ok (.ptr 0 23 tailOrigin) mem os) :=
  .memchr_ok 0 22 66 (2 ^ 64 - 1) (.ptr 0 23) mem os (by
    unfold memchrStep
    change memchrStep.go 0 22 66 (2 ^ 64 - 1) ((mem.blocks 0).get (by decide)) 22 0 = _
    rw [memchrStep.go]
    change memchrStep.go 0 22 66 (2 ^ 64 - 1) ((mem.blocks 0).get (by decide)) 22 1 = _
    rw [memchrStep.go]
    rfl) tailOrigin rfl

/-- A complete unsuccessful search returns null, including a zero count at one-past. -/
theorem memchr_null_within_allocation :
    ExtStep "memchr" [.ptr 0 23 tailOrigin, .int .i32 65, .int .u64 1] mem os (.ok .null mem os) ∧
    ExtStep "memchr" [.ptr 0 24 tailOrigin, .int .i32 65, .int .u64 0] mem os (.ok .null mem os) := by
  constructor
  · apply ExtOk.memchr_ok 0 23 65 1 .null mem os _ tailOrigin rfl
    unfold memchrStep
    change memchrStep.go 0 23 65 1 ((mem.blocks 0).get (by decide)) 23 0 = _
    rw [memchrStep.go]
    change memchrStep.go 0 23 65 1 ((mem.blocks 0).get (by decide)) 23 1 = _
    rw [memchrStep.go]
    rfl
  · apply ExtOk.memchr_ok 0 24 65 0 .null mem os _ tailOrigin rfl
    unfold memchrStep
    change memchrStep.go 0 24 65 0 ((mem.blocks 0).get (by decide)) 24 0 = _
    rw [memchrStep.go]
    rfl

/-- The model cannot read the implicit byte at index 24. -/
theorem memchr_miss_past_allocation :
    ExtStep "memchr" [.ptr 0 23, .int .i32 65, .int .u64 2] mem os .ub := by
  rintro ⟨ret, m', os', h⟩
  generalize hfn : "memchr" = fn at h
  generalize hargs : ([.ptr 0 23, .int .i32 65, .int .u64 2] : List Val) = args at h
  cases h <;> simp_all
  case memchr_ok =>
    rcases hargs with ⟨⟨rfl, rfl, rfl⟩, htarget, hcount⟩
    rename_i c n ret hres _
    cases htarget
    obtain ⟨_, _, _, hn, _⟩ := C99.Proof.memchrStep_spec hres
    have he : (2 : BitVec 64) = BitVec.ofNat 64 n := eq_of_heq (Val.int.inj hcount).2
    have hn2 := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hn2
    change 2 = n at hn2
    subst n
    change memchrStep.go 0 23 65 2 ((mem.blocks 0).get (by decide)) 23 0 = some ret at hres
    rw [memchrStep.go] at hres
    change memchrStep.go 0 23 65 2 ((mem.blocks 0).get (by decide)) 23 1 = some ret at hres
    rw [memchrStep.go] at hres
    contradiction

/-- No multiple of 2^64 can stand in for the zero count of a C call. -/
example : memchrStep mem 0 23 66 (2 ^ 64) = none := rfl

/-- A positive count would overwrite the neighboring member although it still fits the allocation. -/
theorem memmove_one_past_ub :
    ExtStep "memmove" [.ptr 0 16 dst, .ptr 0 0 src, .int .u64 1] mem os .ub := by
  rintro ⟨ret, m', os', h⟩
  generalize hfn : "memmove" = fn at h
  generalize hargs : ([.ptr 0 16 dst, .ptr 0 0 src, .int .u64 1] : List Val) = args at h
  cases h <;> simp_all [dst, PtrOrigin.covers]
  case memmove_ok =>
    rcases hargs with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hcount⟩
    rename_i n _ _ _ _ _
    have hn : n = 0 := by
      have he : decide ((16 : Int) + n ≤ 16) = true := by assumption
      exact_mod_cast (show (n : Int) = 0 by have := of_decide_eq_true he; omega)
    subst n
    contradiction

end C99.Proof.LibcRanges
