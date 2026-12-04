import Machine.Libc

/-! Regression checks for external accesses to subobjects and copies of pointer representations. -/

namespace C99.Proof.LibcRanges

open Machine Machine.Libc

private def src : Option PtrOrigin := some ⟨0, 8, [(0, some "src")]⟩
private def dst : Option PtrOrigin := some ⟨8, 16, [(8, some "dst")]⟩
private def pointee : Option PtrOrigin := some ⟨16, 18, [(16, some "target")]⟩
private def encoded := Mem.encodePtr 0 16 pointee
private def os : OSState := ⟨0, none, none⟩

private def mem : Mem := (Mem.empty.alloc 24 1 .rw .heap 0
  (fun i => if i < 8 then encoded[i]?.getD .undef else .byte 65)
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
