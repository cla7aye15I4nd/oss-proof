import VCGen.LibcSpecs

/-! Byte-range contracts on two distinct members of one allocation. -/

namespace VCGen.LibcSpecsTests

open C99 Machine

private def mem : Mem := (Mem.empty.alloc 6 1 .rw .heap 0
  (fun i => if i = 5 then .undef else .byte (UInt8.ofNat i)) (by decide) (by decide) (by decide)).2
private def os : OSState := ⟨0, none, none⟩
private def left : Option PtrOrigin := some ⟨1, 3, [(1, some "left")]⟩
private def right : Option PtrOrigin := some ⟨3, 5, [(3, some "right")]⟩
private def setSpec := memsetSpec (prog := Sem.progOfTUs []) (cfg := {}) (ext := Libc.ExtStep)
  rfl (fun _ _ _ _ => Iff.rfl)
private def cmpSpec := memcmpSpec (prog := Sem.progOfTUs []) (cfg := {}) (ext := Libc.ExtStep)
  rfl (fun _ _ _ _ => Iff.rfl)

theorem memset_member :
    setSpec.pre mem os [.ptr 0 1 left, .int .i32 42, .int .u64 2] ∧
    ¬ setSpec.pre mem os [.ptr 0 2 left, .int .i32 42, .int .u64 2] ∧
    (∀ rv m' os', setSpec.post mem os [.ptr 0 1 left, .int .i32 42, .int .u64 2] rv m' os' →
      rv = .ptr 0 1 left) := by
  exact ⟨(MemsetPre.ptr_args (os := os)).mpr rfl,
    fun h => Bool.noConfusion ((MemsetPre.ptr_args (os := os)).mp h),
    fun _ _ _ h => (MemsetPost.ptr_args h).1⟩

theorem memcmp_members :
    cmpSpec.pre mem os [.ptr 0 1 left, .ptr 0 3 right, .int .u64 2] ∧
    ¬ cmpSpec.pre mem os [.ptr 0 2 left, .ptr 0 3 right, .int .u64 2] ∧
    ¬ cmpSpec.pre mem os [.ptr 0 1 left, .ptr 0 4 right, .int .u64 2] ∧
    (∀ rv m' os', cmpSpec.post mem os [.ptr 0 1 left, .ptr 0 3 right, .int .u64 2] rv m' os' →
      rv = .int .i32 (-1)) := by
  refine ⟨(MemcmpPre.ptr_args (os := os)).mpr ⟨⟨rfl, [.byte 1, .byte 2], [1, 2], rfl, rfl⟩,
    rfl, [.byte 3, .byte 4], [3, 4], rfl, rfl⟩,
    fun h => Bool.noConfusion ((MemcmpPre.ptr_args (os := os)).mp h).1.1,
    fun h => Bool.noConfusion ((MemcmpPre.ptr_args (os := os)).mp h).2.1, ?_⟩
  intro rv m' os' post
  exact MemcmpPost.compare (bs1 := [1, 2]) (bs2 := [3, 4]) post rfl rfl rfl rfl

/-- The external executions return the destination pointer and the computed byte ordering. -/
theorem member_executions :
    (∃ m', Libc.ExtStep "memset" [.ptr 0 1 left, .int .i32 42, .int .u64 2] mem os
      (.ok (.ptr 0 1 left) m' os)) ∧
    Libc.ExtStep "memcmp" [.ptr 0 1 left, .ptr 0 3 right, .int .u64 2] mem os
      (.ok (.int .i32 (-1)) mem os) := by
  constructor
  · let after := (mem.writeBytes 0 1 [.byte 42, .byte 42]).getD mem
    exact ⟨after, Libc.ExtOk.memset_ok 0 1 42 2 mem after os rfl left rfl⟩
  · exact Libc.ExtOk.memcmp_ok 0 0 1 3 2 [.byte 1, .byte 2] [.byte 3, .byte 4]
      [1, 2] [3, 4] mem os rfl rfl rfl rfl left right rfl rfl

/-- Both ranges fit, but the second operand contains an indeterminate byte. -/
example : ¬ cmpSpec.pre mem os [.ptr 0 1 left, .ptr 0 4 (some ⟨4, 6, []⟩), .int .u64 2] := by
  intro h
  obtain ⟨_, raw, bs, hr, hc⟩ := ((MemcmpPre.ptr_args (os := os)).mp h).2
  change some [.byte 4, .undef] = some raw at hr
  cases hr
  cases hc

example : cmpSpec.pre mem os [.ptr 0 3 left, .ptr 0 5 right, .int .u64 0] :=
  (MemcmpPre.ptr_args (os := os)).mpr ⟨⟨rfl, [], [], rfl, rfl⟩, rfl, [], [], rfl, rfl⟩

end VCGen.LibcSpecsTests
