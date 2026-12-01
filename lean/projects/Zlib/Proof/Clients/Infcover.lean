import Zlib.Code.test.«infcover.c»
import VCGen.Gen

namespace Zlib.Proof.Clients.Infcover
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Examples.infcover
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The translated callback fields have the upstream LP64 layout and the
expected allocation and release function-pointer types. -/
theorem callbackFieldLayouts :
    fieldLayout? (collectTagEnv sourceTU.items) (.structTy "z_stream_s") "zalloc" =
      some (64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32),
         .typedef "uInt" (.int .u32)] false)) ∧
    fieldLayout? (collectTagEnv sourceTU.items) (.structTy "z_stream_s") "zfree" =
      some (72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) := by
  constructor <;> cbv

/-- The real infcover allocator accepts an opaque pointer and two unsigned
32-bit operands with no argument coercion loss. -/
theorem memAllocABI (m : Mem) (zone : BlockId) (zoneOff : Int64) (count size : BitVec 32) :
    Sem.coerceCallArgs m (sourceTU_fn_mem_alloc.params.map (·.ty)) sourceTU_fn_mem_alloc.variadic
      ([.ptr zone zoneOff, .int .u32 count, .int .u32 size].map (·, .void)) =
      some [.ptr zone zoneOff, .int .u32 count, .int .u32 size] := by
  change Sem.coerceCallArgs m _ false _ = _
  apply coerceCallArgs_of_valScalarTyped (by rfl)
  intro pv hp
  simp [sourceTU_fn_mem_alloc] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩

/-- The matching real release function accepts the same opaque pointer and an
allocation pointer without changing either value. -/
theorem memFreeABI (m : Mem) (zone block : BlockId) (zoneOff blockOff : Int64) :
    Sem.coerceCallArgs m (sourceTU_fn_mem_free.params.map (·.ty)) sourceTU_fn_mem_free.variadic
      ([.ptr zone zoneOff, .ptr block blockOff].map (·, .void)) =
      some [.ptr zone zoneOff, .ptr block blockOff] := by
  change Sem.coerceCallArgs m _ false _ = _
  apply coerceCallArgs_of_valScalarTyped (by rfl)
  intro pv hp
  simp [sourceTU_fn_mem_free] at hp
  rcases hp with rfl | rfl <;> exact Or.inr ⟨_, _, rfl⟩

/-- The allocator has a deliberate null-opaque failure branch; the ABI also
accepts the null form of that first argument. -/
theorem memAllocNullABI (m : Mem) (count size : BitVec 32) :
    Sem.coerceCallArgs m (sourceTU_fn_mem_alloc.params.map (·.ty)) sourceTU_fn_mem_alloc.variadic
      ([.null, .int .u32 count, .int .u32 size].map (·, .void)) =
      some [.null, .int .u32 count, .int .u32 size] := by
  change Sem.coerceCallArgs m _ false _ = _
  apply coerceCallArgs_of_valScalarTyped (by rfl)
  intro pv hp
  simp [sourceTU_fn_mem_alloc] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact ⟨_, rfl⟩ | exact Or.inl rfl
/-- The allocator's u32 operands fit when multiplied in the LP64 size type. -/
theorem allocProductFits (count size : BitVec 32) :
    count.toNat * size.toNat < 2 ^ 64 := by
  have hc : count.toNat < 2 ^ 32 := count.isLt
  have hs : size.toNat < 2 ^ 32 := size.isLt
  have h : count.toNat * size.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  omega
end Zlib.Proof.Clients.Infcover
