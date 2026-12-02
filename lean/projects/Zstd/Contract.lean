import C99.Spec

namespace Zstd.Spec
open Machine

/-- zstd represents errors as the negation of an error number in a size_t. -/
def ErrorFlag (code : UInt64) (ret : UInt32) : Prop :=
  ret = (if code > 0 - 120 then 1 else 0)

def ErrorCode (code : UInt64) (ret : UInt32) : Prop :=
  ret = (if code > 0 - 120 then (0 - code).toUInt32 else 0)

/-- The pinned version string, including its terminator, remains readable in a static block. -/
def VersionText (m : Mem) (rv : Val) : Prop :=
  ∃ b blk, rv = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = 6 ∧ (∀ i, i < 6 → blk.bytes i = .byte (("1.6.0".toUTF8[i]?).getD 0)) ∧
    m.strlenAt b 0 = some 5

end Zstd.Spec
