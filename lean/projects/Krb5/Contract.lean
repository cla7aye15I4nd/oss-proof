import C99.Spec

namespace Krb5.Spec

open C99 Machine C99.Spec

/-- The 63-character base-64 alphabet used to encode MIT Kerberos error-table names. -/
def EtCharSet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_"

/-- Extract the 6-bit symbol at slot `i` (`i ∈ {3, 2, 1, 0}`) after shifting off the
8-bit error-code offset. -/
def etSlot (num : UInt64) (i : Nat) : Nat :=
  (((num >>> 8) >>> UInt64.ofNat (6 * i)) &&& 63).toNat

/-- Pure list of non-NUL ASCII bytes emitted by `error_table_name_r` for table number `num`. -/
def etNameBytes (num : UInt64) : List UInt8 :=
  ([3, 2, 1, 0].filterMap fun i =>
    let ch := etSlot num i
    if ch = 0 then none else some ((EtCharSet.toUTF8[ch - 1]?).getD 0))

/-- `outbuf` holds the NUL-terminated error-table name for `num` (at most 4 bytes plus NUL)
and `ret` returns `outbuf`. -/
def EtNameResult (m : Mem) (num : UInt64) (outbuf ret : Val) : Prop :=
  let bs := etNameBytes num
  ret = outbuf ∧
  ∃ b off blk, outbuf = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (bs.length + 1) = true ∧
    (∀ i < bs.length, blk.bytes (off.toInt.toNat + i) = .byte (bs[i]?.getD 0)) ∧
    blk.bytes (off.toInt.toNat + bs.length) = .byte 0 ∧
    m.strlenAt b off = some bs.length

/-- `error_table_name(num)` writes the NUL-terminated error-table name for `num` into its
internal static buffer and returns a pointer to it. -/
def EtStaticResult (m : Mem) (num : UInt64) (ret : Val) : Prop :=
  ∃ b blk, ret = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
    EtNameResult m num ret ret

end Krb5.Spec
