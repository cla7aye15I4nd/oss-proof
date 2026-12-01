import C99.Spec

/-! External C-boundary contracts are summarized in `docs/SAFETY.md`, section “libpsl external contracts”. -/

namespace Libpsl.External.Strings

open C99 Machine C99.Spec

def coveredSymbols : List String := ["strchr", "strcmp", "strcpy", "strstr", "strncmp", "atoi"]

def CStringBytes (m : Mem) (b : BlockId) (off : Int64) : Option (List UInt8) := do
  let len ← m.strlenAt b off
  let raw ← m.readBytes b off (len + 1)
  let bytes ← Libc.allConcreteBytes raw
  guard (bytes.length = len + 1)
  guard (bytes.getLast? = some 0)
  return bytes.take len

def CStringData (m : Mem) (p : Val) (bytes : List UInt8) : Prop :=
  ∃ b off, p = .ptr b off ∧ CStringBytes m b off = some bytes

def strcmpBytes (a b : List UInt8) : Int32 :=
  Libc.memcmpBytes (a ++ [0]) (b ++ [0])

def comparisonByte (m : Mem) (b : BlockId) (off : Int64) (i : Nat) : Option UInt8 := do
  let blk ← m.blocks b
  guard (Mem.inBounds blk off (i + 1))
  let .byte v := blk.bytes (off.toInt.toNat + i) | none
  return v

def strncmpAt (m : Mem) (a b : BlockId) (oa ob : Int64) (i : Nat) : Nat → Option Int32
  | 0 => some 0
  | n + 1 => do
    let x ← comparisonByte m a oa i
    let y ← comparisonByte m b ob i
    if x < y then return -1
    if y < x then return 1
    if x == 0 then return 0
    strncmpAt m a b oa ob (i + 1) n

def sameSign (actual expected : Int32) : Prop :=
  compare actual.toInt 0 = compare expected.toInt 0

def hasPrefixBytes : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && hasPrefixBytes xs ys

def findSubsequence (haystack needle : List UInt8) : Option Nat :=
  if hasPrefixBytes needle haystack then some 0 else
    match haystack with
    | [] => none
    | _ :: rest => (findSubsequence rest needle).map Nat.succ
termination_by haystack.length
decreasing_by simp_wf

def strstrResult (b : BlockId) (off : Int64) (haystack needle : List UInt8) : Val :=
  match findSubsequence haystack needle with
  | some i => .ptr b (Int64.ofInt (off.toInt + (i : Int)))
  | none => .null

def cWhitespace (b : UInt8) : Bool :=
  b.toNat == 32 || decide (9 ≤ b.toNat ∧ b.toNat ≤ 13)

def dropCWhitespace : List UInt8 → List UInt8
  | b :: rest => if cWhitespace b then dropCWhitespace rest else b :: rest
  | [] => []

def decimalDigits : List UInt8 → Nat × Nat
  | [] => (0, 0)
  | b :: rest =>
      if 48 ≤ b.toNat && b.toNat ≤ 57 then
        let (tail, count) := decimalDigits rest
        ((b.toNat - 48) * 10 ^ count + tail, count + 1)
      else (0, 0)

def parseDecimal (bytes : List UInt8) : Option Int := Id.run do
  let trimmed := dropCWhitespace bytes
  let (negative, digits) := match trimmed with
    | 43 :: rest => (false, rest)
    | 45 :: rest => (true, rest)
    | _ => (false, trimmed)
  let (value, count) := decimalDigits digits
  if count == 0 then return none
  let value : Int := value
  return some (if negative then -value else value)

def longMax : Int := 2 ^ 63 - 1
def longMin : Int := -(2 ^ 63)

def strtolOverflow (bytes : List UInt8) : Bool :=
  match parseDecimal bytes with
  | none => false
  | some value => value > longMax || value < longMin

def strtol10Value (bytes : List UInt8) : Int :=
  match parseDecimal bytes with
  | none => 0
  | some value => if value > longMax then longMax else if value < longMin then longMin else value

inductive StringStep : String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | strchr (b : BlockId) (off : Int64) (c : BitVec 32) (bytes : List UInt8)
      (m : Mem) (os : OSState) (ret : Val)
      (hs : CStringBytes m b off = some bytes)
      (hr : Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (bytes.length + 1) = some ret) :
      StringStep "strchr" [.ptr b off, .int .i32 c] m os ret m os
  | strcmp (b1 b2 : BlockId) (o1 o2 : Int64) (a b : List UInt8) (m : Mem) (os : OSState)
      (r : Int32) (h1 : CStringBytes m b1 o1 = some a) (h2 : CStringBytes m b2 o2 = some b)
      (sign : sameSign r (strcmpBytes a b)) :
      StringStep "strcmp" [.ptr b1 o1, .ptr b2 o2] m os (.int .i32 r.toBitVec) m os
  | strncmp (b1 b2 : BlockId) (o1 o2 : Int64) (n : BitVec 64) (expected r : Int32)
      (m : Mem) (os : OSState) (read : strncmpAt m b1 b2 o1 o2 0 n.toNat = some expected)
      (sign : sameSign r expected) :
      StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os (.int .i32 r.toBitVec) m os
  | strstr (bh bn : BlockId) (oh on_ : Int64) (hay needle : List UInt8)
      (m : Mem) (os : OSState)
      (hh : CStringBytes m bh oh = some hay) (hn : CStringBytes m bn on_ = some needle)
      :
      StringStep "strstr" [.ptr bh oh, .ptr bn on_] m os
        (strstrResult bh oh hay needle) m os
  | atoi (b : BlockId) (off : Int64) (bytes : List UInt8) (m : Mem) (os : OSState)
      (hs : CStringBytes m b off = some bytes) (hn : strtolOverflow bytes = false) :
      StringStep "atoi" [.ptr b off] m os
        (.int .i32 (BitVec.ofInt 32 (strtol10Value bytes))) m os
  | atoi_range (b : BlockId) (off : Int64) (bytes : List UInt8) (m m' : Mem) (os : OSState)
      (hs : CStringBytes m b off = some bytes) (ho : strtolOverflow bytes = true)
      (herr : Libc.writeErrno m os 34 = some m')
      (hframe : FramePreserved m m' (fun b => b = os.errnoBlk)) :
      StringStep "atoi" [.ptr b off] m os
        (.int .i32 (BitVec.ofInt 32 (strtol10Value bytes))) m' os

inductive StrcpyStep : List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | copy (bd bs : BlockId) (od os_ : Int64) (bytes : List UInt8)
      (m m' : Mem) (os : OSState)
      (hs : CStringBytes m bs os_ = some bytes)
      (hw : C99.Spec.Writable m (.ptr bd od) (bytes.length + 1))
      (hdis : bd ≠ bs ∨ od.toInt + (bytes.length + 1 : Nat) ≤ os_.toInt ∨
        os_.toInt + (bytes.length + 1 : Nat) ≤ od.toInt)
      (hwrite : m.writeBytes bd od ((bytes ++ [0]).map MemByte.byte) = some m')
      (hframe : FramePreserved m m' (fun b => b = bd)) :
      StrcpyStep [.ptr bd od, .ptr bs os_] m os (.ptr bd od) m' os

def StringOutcome (name : String) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok ret m' os' =>
      if name == "strcpy" then StrcpyStep args m os ret m' os'
      else StringStep name args m os ret m' os'
  | .ub =>
      if name == "strcpy" then ¬ ∃ ret m' os', StrcpyStep args m os ret m' os'
      else ¬ ∃ ret m' os', StringStep name args m os ret m' os'

def strchrPre (args : List Val) (m : Mem) : Prop :=
  ∃ b off c bytes ret, args = [.ptr b off, .int .i32 c] ∧
    CStringBytes m b off = some bytes ∧
    Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (bytes.length + 1) = some ret

def strcmpPre (args : List Val) (m : Mem) : Prop :=
  ∃ b1 b2 o1 o2 a b, args = [.ptr b1 o1, .ptr b2 o2] ∧
    CStringBytes m b1 o1 = some a ∧ CStringBytes m b2 o2 = some b

def strncmpPre (args : List Val) (m : Mem) : Prop :=
  ∃ b1 b2 o1 o2 n r, args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] ∧
    strncmpAt m b1 b2 o1 o2 0 n.toNat = some r

def strcpyPre (args : List Val) (m : Mem) : Prop :=
  ∃ bd bs od so bytes m', args = [.ptr bd od, .ptr bs so] ∧
    CStringBytes m bs so = some bytes ∧ C99.Spec.Writable m (.ptr bd od) (bytes.length + 1) ∧
    (bd ≠ bs ∨ od.toInt + (bytes.length + 1 : Nat) ≤ so.toInt ∨
      so.toInt + (bytes.length + 1 : Nat) ≤ od.toInt) ∧
    m.writeBytes bd od ((bytes ++ [0]).map MemByte.byte) = some m' ∧
    FramePreserved m m' (fun b => b = bd)

def strstrPre (args : List Val) (m : Mem) : Prop :=
  ∃ bh bn oh on_ hay needle, args = [.ptr bh oh, .ptr bn on_] ∧
    CStringBytes m bh oh = some hay ∧ CStringBytes m bn on_ = some needle

/-- The `atoi` source string must be valid. If glibc's internal `strtol` overflows
`long`, its documented `ERANGE` write must be supported by the errno cell. -/
def atoiPre (args : List Val) (m : Mem) (os : OSState) : Prop :=
  ∃ b off bytes, args = [.ptr b off] ∧ CStringBytes m b off = some bytes ∧
    (strtolOverflow bytes = true → ∃ m', Libc.writeErrno m os 34 = some m' ∧
      FramePreserved m m' (fun b => b = os.errnoBlk))

/-- Fixed handler contract for all string and numeric libc routines in this module. -/
structure StringsContracts (ext : ExtHandler) : Prop where
  strchr : ∀ args m os out, ext "strchr" args m os out ↔ StringOutcome "strchr" args m os out
  strcmp : ∀ args m os out, ext "strcmp" args m os out ↔ StringOutcome "strcmp" args m os out
  strcpy : ∀ args m os out, ext "strcpy" args m os out ↔ StringOutcome "strcpy" args m os out
  strstr : ∀ args m os out, ext "strstr" args m os out ↔ StringOutcome "strstr" args m os out
  strncmp : ∀ args m os out, ext "strncmp" args m os out ↔ StringOutcome "strncmp" args m os out
  atoi : ∀ args m os out, ext "atoi" args m os out ↔ StringOutcome "atoi" args m os out

def model : ExtHandler := fun name args m os out =>
  match name with
  | "strchr" | "strcmp" | "strcpy" | "strstr" | "strncmp" | "atoi" =>
      StringOutcome name args m os out
  | _ => False

end Libpsl.External.Strings
