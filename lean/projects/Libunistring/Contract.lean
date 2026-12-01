import C99.Spec

/-!
# GNU libunistring contract vocabulary (`Libunistring.Spec`)

Readable UTF-32 code-unit slices and the Unicode scalar value validity specification for
`u32_check`.
-/

namespace Libunistring.Spec
open C99 Machine C99.Sem

/-- A 32-bit UTF-32 code unit is a valid Unicode scalar value: outside the surrogate range
`[0xD800, 0xDFFF]` and strictly below `0x110000`. -/
def ValidUnicodeScalar (c : UInt32) : Prop :=
  c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000)

/-- Read the `i`-th `uint32_t` element starting at `(b, off)`. -/
def readU32At (m : Mem) (b : BlockId) (off : Int64) (i : Nat) : Option UInt32 := do
  match ← readVal [] m b (Int64.ofInt (off.toInt + 4 * (i : Int))) (.int .u32) with
  | .int .u32 bv => some (UInt32.ofBitVec bv)
  | _ => none

/-- A readable, 4-byte-aligned (when non-empty) slice of `n` `uint32_t` units starting at `s`.
Under strict C17 pointer arithmetic, `s` points into (or one past the end of) a live block even
when `n = 0`. -/
def ReadableU32 (m : Mem) (s : Val) (n : UInt64) : Prop :=
  ∃ b off blk, s = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (4 * n.toNat) = true ∧
    (n.toNat = 0 ∨ Mem.isAligned blk off 4 = true) ∧
    ∀ i < 4 * n.toNat, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte

/-- `u32_check(s, n)` returns `NULL` iff all `n` units are valid Unicode scalar values;
otherwise it returns a pointer to the first invalid unit. -/
def U32CheckResult (m : Mem) (s : Val) (n : UInt64) (rv : Val) : Prop :=
  ∀ b off, s = .ptr b off →
    (rv = .null ∧ ∀ i < n.toNat, ∃ c, readU32At m b off i = some c ∧ ValidUnicodeScalar c) ∨
    (∃ i < n.toNat, rv = .ptr b (Int64.ofInt (off.toInt + 4 * (i : Int))) ∧
      (∀ j < i, ∃ c, readU32At m b off j = some c ∧ ValidUnicodeScalar c) ∧
      (∃ c, readU32At m b off i = some c ∧ ¬ ValidUnicodeScalar c))

end Libunistring.Spec
