import C99.Spec
namespace Libunistring.Spec
open C99 Machine C99.Sem C99.Spec
def ValidUnicodeScalar (c : UInt32) : Prop :=
  c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000)
def readU32At (m : Mem) (b : BlockId) (off : Int64) (i : Nat) : Option UInt32 := do
  match ← readVal [] m b (Int64.ofInt (off.toInt + 4 * (i : Int))) (.int .u32) with
  | .int .u32 bv => some (UInt32.ofBitVec bv) | _ => none
def ReadableSlice (m : Mem) (s : Val) (esize n : Nat) : Prop :=
  ∃ b off blk, s = .ptr b off ∧ m.blocks b = some blk ∧ Mem.inBounds blk off (esize * n) = true ∧
    (n = 0 ∨ Mem.isAligned blk off esize = true) ∧
    ∀ i < esize * n, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte
def WritableSlice (m : Mem) (s : Val) (esize n : Nat) : Prop :=
  ∃ b off blk, s = .ptr b off ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk off (esize * n) = true ∧ (n = 0 ∨ Mem.isAligned blk off esize = true)
def DisjointSlice (p1 : Val) (n1 : Nat) (p2 : Val) (n2 : Nat) : Prop :=
  ∀ b1 o1 b2 o2, p1 = .ptr b1 o1 → p2 = .ptr b2 o2 →
    b1 ≠ b2 ∨ o1.toInt + n1 ≤ o2.toInt ∨ o2.toInt + n2 ≤ o1.toInt
def ReadableU32 (m : Mem) (s : Val) (n : UInt64) : Prop := ReadableSlice m s 4 n.toNat
def ReadableUnits (m : Mem) (s : Val) (k : Int32) (n : UInt64) : Prop := ReadableSlice m s k.toInt.toNat n.toNat
def WritableUnits (m : Mem) (s : Val) (k : Int32) (n : UInt64) : Prop := WritableSlice m s k.toInt.toNat n.toNat
def WritableUnitsS (m : Mem) (s : Val) (k : Int32) (n : Int64) : Prop :=
  n.toInt ≤ 0 ∨ WritableSlice m s k.toInt.toNat n.toInt.toNat
def WritableU32Cell (m : Mem) (p : Val) : Prop := WritableSlice m p 4 1
def ReadableU32Cell (m : Mem) (p : Val) : Prop := ReadableSlice m p 4 1
def DisjointPuc (puc s : Val) (k : Int32) (n : UInt64) : Prop := DisjointSlice puc 4 s (k.toInt.toNat * n.toNat)
def DisjointSlices (p1 p2 : Val) (k : Int32) (n : UInt64) : Prop :=
  DisjointSlice p1 (k.toInt.toNat * n.toNat) p2 (k.toInt.toNat * n.toNat)
def U32CheckResult (m : Mem) (s : Val) (n : UInt64) (rv : Val) : Prop :=
  ∀ b off, s = .ptr b off →
    (rv = .null ∧ ∀ i < n.toNat, ∃ c, readU32At m b off i = some c ∧ ValidUnicodeScalar c) ∨
    (∃ i < n.toNat, rv = .ptr b (Int64.ofInt (off.toInt + 4 * (i : Int))) ∧
      (∀ j < i, ∃ c, readU32At m b off j = some c ∧ ValidUnicodeScalar c) ∧
      (∃ c, readU32At m b off i = some c ∧ ¬ ValidUnicodeScalar c))
def UnitStrDisj (m : Mem) (s puc : Val) (k : Int32) : Prop :=
  ∃ len b off, s = .ptr b off ∧ ReadableSlice m s k.toInt.toNat (len + 1) ∧
    m.readBytes b (Int64.ofInt (off.toInt + k.toInt * len)) k.toInt.toNat =
      some (List.replicate k.toInt.toNat (.byte 0)) ∧ DisjointSlice puc 4 s (k.toInt.toNat * (len + 1))
def UnitStr (m : Mem) (s : Val) (k : Int32) : Prop := UnitStrDisj m s .null k
def CStrDisj (m : Mem) (s puc : Val) : Prop :=
  ∃ b off len, s = .ptr b off ∧ m.strlenAt b off = some len ∧ DisjointSlice puc 4 s (len + 1)
def ReadableBack (m : Mem) (s start puc : Val) (k : Int32) : Prop :=
  ∃ b o0 o1, ∃ n : Nat, start = .ptr b o0 ∧ s = .ptr b o1 ∧ o1.toInt = o0.toInt + k.toInt * (n : Int) ∧
    ReadableSlice m start k.toInt.toNat n ∧ DisjointSlice puc 4 start (k.toInt.toNat * n)
def PtrAt (p : Val) (k : Int32) (n : UInt64) (rv : Val) : Prop :=
  ∀ b off, p = .ptr b off → rv = .ptr b (Int64.ofInt (off.toInt + k.toInt * n.toNat))
def PrevPost (start s rv : Val) : Prop :=
  rv = .null ∨ ∃ b o0 o1 o, start = .ptr b o0 ∧ s = .ptr b o1 ∧ rv = .ptr b o ∧ o0.toInt ≤ o.toInt ∧ o.toInt < o1.toInt
def NextPost (s rv : Val) : Prop := rv = .null ∨ ∃ b o0 o, s = .ptr b o0 ∧ rv = .ptr b o ∧ o0.toInt < o.toInt
def UninormOk (tags : TypeEnv) (m : Mem) (nf : Val) : Prop :=
  (readField? tags m nf "unicode_normalization_form" "decomposing_variant").isSome
def UninormPost (tags : TypeEnv) (m : Mem) (nf rv : Val) : Prop :=
  readField? tags m nf "unicode_normalization_form" "decomposing_variant" = some rv
def CStrLenPost (m : Mem) (s : Val) (n : UInt64) : Prop :=
  ∀ b off len, s = .ptr b off → m.strlenAt b off = some len → n.toNat = len
end Libunistring.Spec
