import C99.Spec

namespace Libidn2.Spec

open C99 Machine

def Freeable (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap

def Released (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧
  ∀ b, p = .ptr b 0 → m'.blocks b = none ∧ ∀ k, k ≠ b → m'.blocks k = m.blocks k

/-- A live read-only global NUL-terminated C string of positive length. -/
def ConstCString (m : Mem) (p : Val) : Prop :=
  ∃ b blk, ∃ s : String, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.perm = .ro ∧
    blk.kind = .global ∧ 0 < s.utf8ByteSize ∧ blk.size = s.utf8ByteSize + 1 ∧
    (∀ i, i < s.utf8ByteSize + 1 → blk.bytes i = .byte ((s.toUTF8[i]?).getD 0)) ∧
    blk.bytes s.utf8ByteSize = .byte 0

/-- `n` initialized readable bytes at arbitrary `(block, offset)`. -/
def ReadBuf (m : Mem) (p : Val) (n : Nat) : Prop :=
  ∃ b off raw bs, p = .ptr b off ∧ m.readBytes b off n = some raw ∧
    Libc.allConcreteBytes raw = some bs

/-- `n` writable bytes at arbitrary `(block, offset)`. -/
def WriteBuf (m : Mem) (p : Val) (n : Nat) : Prop :=
  ∃ b off, p = .ptr b off ∧ Libc.validWritableRange m b off n = true

/-- Natural C99 alignment at arbitrary `(block, offset)`. -/
def Aligned (m : Mem) (p : Val) (al : Nat) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ Mem.isAligned blk off al = true

def ValidCStr (m : Mem) (p : Val) : Prop :=
  ∃ b off len, p = .ptr b off ∧ m.strlenAt b off = some len

def StrlenResult (m : Mem) (p : Val) (rv : UInt64) : Prop :=
  ∃ b off, p = .ptr b off ∧ m.strlenAt b off = some rv.toNat

def MemeqResult (m : Mem) (s1 s2 : Val) (n : UInt64) (rv : Val) : Prop :=
  ∃ b1 o1 b2 o2 raw1 raw2 bs1 bs2,
    s1 = .ptr b1 o1 ∧ s2 = .ptr b2 o2 ∧
    m.readBytes b1 o1 n.toNat = some raw1 ∧ Libc.allConcreteBytes raw1 = some bs1 ∧
    m.readBytes b2 o2 n.toNat = some raw2 ∧ Libc.allConcreteBytes raw2 = some bs2 ∧
    rv = .int .u8 (if Libc.memcmpBytes bs1 bs2 = 0 then 1 else 0)

def CopyU32Pre (m : Mem) (dest src : Val) (n : UInt64) : Prop :=
  n = 0 ∨ ∃ bd od bs os_, dest = .ptr bd od ∧ src = .ptr bs os_ ∧
    Libc.ptrDisjointOrEq bd od bs os_ (n.toNat * 4) = true ∧
    ReadBuf m src (n.toNat * 4) ∧ WriteBuf m dest (n.toNat * 4)

def CopyU32Post (m m' : Mem) (dest src : Val) (n : UInt64) (rv : Val) : Prop :=
  rv = dest ∧ (n ≠ 0 → ∃ bd od bs os_ raw, dest = .ptr bd od ∧ src = .ptr bs os_ ∧
    m.readBytes bs os_ (n.toNat * 4) = some raw ∧ m'.readBytes bd od (n.toNat * 4) = some raw ∧
    WriteBuf m' rv (n.toNat * 4))

def ReadStat (m : Mem) (st : Val) : Prop := ReadBuf m st 144 ∧ Aligned m st 8

def ReadI64At (m : Mem) (st : Val) (foff : Int64) (rv : Int64) : Prop :=
  ∃ b off, st = .ptr b off ∧
    C99.Sem.readVal {} m b (off + foff) (.int .i64) = some (.int .i64 rv.toBitVec)

def WritableFlags (m : Mem) (fp : Val) : Prop := WriteBuf m fp 4 ∧ ReadBuf m fp 4 ∧ Aligned m fp 4

def SetErrFlags (m m' : Mem) (fp : Val) : Prop :=
  ∃ b off, ∃ old : BitVec 32, fp = .ptr b off ∧
    C99.Sem.readVal {} m b off (.int .i32) = some (.int .i32 old) ∧
    C99.Sem.readVal {} m' b off (.int .i32) = some (.int .i32 (old ||| 32#32))

def BoolVal (rv : Val) (b : Bool) : Prop := rv = .int .u8 (if b then 1 else 0)

end Libidn2.Spec
