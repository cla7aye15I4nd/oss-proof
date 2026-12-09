import Std.Data.TreeMap
import Semantics.Value

/-!
# Byte-Block Memory Model with Subobject Bounds, Allocator Domains, and Stack Depth (`Semantics.Mem`)

Part of the private `Semantics/` layer. Upper proofs NEVER access `Mem.blocks` directly;
they reason solely through the algebraic axioms in `Logic.Interface.SepAlg`.

Key properties of the memory model:
1. `AllocDomain` per block: prevents cross-allocator `free`;
2. Subobject bounds `SubObj` checked on pointer arithmetic & dereference;
3. Call-stack frame depth tracking (`stackDepth` / `maxStackDepth`): captures unbounded
   recursion stack overflow;
4. Explicit liveness check available for pointer equality/inequality.
-/

namespace Semantics

open Core

inductive Perm where
  | ro | rw
  deriving DecidableEq, Repr, Inhabited, BEq

structure Block where
  size : Nat
  align : Nat
  perm : Perm
  domain : AllocDomain
  baseAddr : UInt64
  byteArr : Array MemByte
  bytesLen : byteArr.size = size
  sizeLt : size < ptrDiffLimit
  alignPos : 0 < align
  baseAligned : baseAddr.toNat % align = 0

def Block.bytes (blk : Block) (i : Nat) : MemByte :=
  blk.byteArr.getD i .undef

structure Mem where
  blockArr : Array (Option Block)
  stackDepth : Nat := 0
  maxStackDepth : Nat := 1024
  strPoolMap : Std.TreeMap (List UInt8) BlockId := {}

namespace Mem

def blocks (m : Mem) (b : BlockId) : Option Block :=
  m.blockArr.getD b none

def nextBlock (m : Mem) : BlockId :=
  m.blockArr.size

def strPool (m : Mem) (bs : List UInt8) : Option BlockId :=
  m.strPoolMap[bs]?

theorem fresh (m : Mem) (b : BlockId) (hb : m.nextBlock ≤ b) : m.blocks b = none := by
  simp only [blocks, nextBlock, Array.getD] at hb ⊢
  simp [Nat.not_lt.mpr hb]

def empty (maxStackDepth : Nat := 1024) : Mem where
  blockArr := #[]
  stackDepth := 0
  maxStackDepth := maxStackDepth

def fullSubObj (blk : Block) : SubObj :=
  ⟨0, blk.size, Nat.zero_le _⟩

def alloc (m : Mem) (size align : Nat) (perm : Perm) (domain : AllocDomain)
    (baseAddr : UInt64) (init : Nat → MemByte)
    (hsz : size < ptrDiffLimit) (hal : 0 < align)
    (hba : baseAddr.toNat % align = 0) : BlockId × Mem :=
  let blk : Block := {
    size, align, perm, domain, baseAddr
    byteArr := Array.ofFn (n := size) (fun i => init i.val)
    bytesLen := Array.size_ofFn
    sizeLt := hsz, alignPos := hal, baseAligned := hba
  }
  (m.blockArr.size, { m with blockArr := m.blockArr.push (some blk) })

def dropBlock (m : Mem) (bid : BlockId) : Mem :=
  { m with blockArr := m.blockArr.setIfInBounds bid none }

/-- Free a heap block only if it belongs to the expected `AllocDomain` (prevents cross-allocator `free`). -/
def freeInDomain (m : Mem) (bid : BlockId) (expected : AllocDomain) : Option Mem :=
  match m.blocks bid with
  | some blk => if blk.domain == expected then some (m.dropBlock bid) else none
  | none => none

def freeStack (m : Mem) (bids : List BlockId) : Mem :=
  { m with blockArr := bids.foldl (fun arr bid =>
      match arr.getD bid none with
      | some blk => if blk.domain == .stack then arr.setIfInBounds bid none else arr
      | none => arr) m.blockArr }

def pushFrame (m : Mem) : Option Mem :=
  if m.stackDepth < m.maxStackDepth then
    some { m with stackDepth := m.stackDepth + 1 }
  else none

def popFrame (m : Mem) : Mem :=
  { m with stackDepth := m.stackDepth - 1 }

/-- Check `[off, off + len)` lies within BOTH the subobject `sub` AND the live block `blk`. -/
def inSubBounds (blk : Block) (sub : SubObj) (off : Int64) (len : Nat) : Bool :=
  0 ≤ off.toInt &&
  decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat + len ≤ sub.hi ∧ sub.hi ≤ blk.size)

def isAligned (blk : Block) (off : Int64) (align : Nat) : Bool :=
  0 ≤ off.toInt && align > 0 && decide ((blk.baseAddr.toNat + off.toInt.toNat) % align == 0)

def readBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) :
    Option (List MemByte) := do
  let blk ← m.blocks b
  guard (inSubBounds blk sub off len)
  let base := off.toInt.toNat
  return (List.range len).map fun i => blk.bytes (base + i)

def writeArr (arr : Array MemByte) (off : Nat) : List MemByte → Array MemByte
  | [] => arr
  | b :: rest => writeArr (arr.setIfInBounds off b) (off + 1) rest

theorem writeArr_size (arr : Array MemByte) (off : Nat) (bs : List MemByte) :
    (writeArr arr off bs).size = arr.size := by
  induction bs generalizing arr off with
  | nil => rfl
  | cons _ rest ih => simp [writeArr, ih]

def writeBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (bs : List MemByte) :
    Option Mem :=
  match m.blocks b with
  | none => none
  | some blk =>
    if blk.perm == .rw && inSubBounds blk sub off bs.length then
      let base := off.toInt.toNat
      let arr0 := m.blockArr.setIfInBounds b none
      let blk' : Block := {
        blk with
        byteArr := writeArr blk.byteArr base bs
        bytesLen := (writeArr_size blk.byteArr base bs).trans blk.bytesLen
      }
      some { m with blockArr := arr0.setIfInBounds b (some blk') }
    else none

/-- Scan a NUL-terminated readable C string within `sub` of live block `b`. -/
def strlenAt (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat := do
  let blk ← m.blocks b
  guard (0 ≤ off.toInt && decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size))
  let start := off.toInt.toNat
  let rec go (i : Nat) : Option Nat :=
    if _ : i < sub.hi then
      match blk.bytes i with
      | .byte 0 => some (i - start)
      | .byte _ => go (i + 1)
      | _ => none
    else none
  termination_by sub.hi - i
  go start

def encodeInt (k : IntKind) (v : BitVec k.bits) : List MemByte :=
  (List.range k.bytes).map fun i =>
    MemByte.byte (UInt8.ofNat ((v.toNat >>> (8 * i)) % 256))

def decodeInt (k : IntKind) (bs : List MemByte) : Option (BitVec k.bits) := do
  guard (bs.length == k.bytes)
  let rec go (acc shift : Nat) : List MemByte → Option Nat
    | [] => some acc
    | .byte b :: rest => go (acc ||| (b.toNat <<< shift)) (shift + 8) rest
    | _ => none
  let n ← go 0 0 bs
  return BitVec.ofNat k.bits n

def encodePtr (b : BlockId) (off : Int64) (sub : SubObj) : List MemByte :=
  (List.range 8).map fun i =>
    if h : i < 8 then MemByte.ptrFrag b off sub ⟨i, h⟩ else MemByte.undef

def encodeFnPtr (sym : SymRef) (sig : CTy) : List MemByte :=
  (List.range 8).map fun i =>
    if h : i < 8 then MemByte.fnFrag sym sig ⟨i, h⟩ else MemByte.undef

def encodeNull : List MemByte := List.replicate 8 (.byte 0)

def decodePtr (bs : List MemByte) : Option Val := do
  guard (bs.length == 8)
  if bs.all (· == MemByte.byte 0) then return .null
  match bs with
  | [.ptrFrag b o s ⟨0, _⟩, .ptrFrag b1 o1 s1 ⟨1, _⟩, .ptrFrag b2 o2 s2 ⟨2, _⟩,
     .ptrFrag b3 o3 s3 ⟨3, _⟩, .ptrFrag b4 o4 s4 ⟨4, _⟩, .ptrFrag b5 o5 s5 ⟨5, _⟩,
     .ptrFrag b6 o6 s6 ⟨6, _⟩, .ptrFrag b7 o7 s7 ⟨7, _⟩] =>
    guard (b == b1 && b == b2 && b == b3 && b == b4 && b == b5 && b == b6 && b == b7 &&
           o == o1 && o == o2 && o == o3 && o == o4 && o == o5 && o == o6 && o == o7 &&
           s == s1 && s == s2 && s == s3 && s == s4 && s == s5 && s == s6 && s == s7)
    return .ptr b o s
  | [.fnFrag sy sg ⟨0, _⟩, .fnFrag sy1 sg1 ⟨1, _⟩, .fnFrag sy2 sg2 ⟨2, _⟩,
     .fnFrag sy3 sg3 ⟨3, _⟩, .fnFrag sy4 sg4 ⟨4, _⟩, .fnFrag sy5 sg5 ⟨5, _⟩,
     .fnFrag sy6 sg6 ⟨6, _⟩, .fnFrag sy7 sg7 ⟨7, _⟩] =>
    guard (sy == sy1 && sy == sy2 && sy == sy3 && sy == sy4 && sy == sy5 && sy == sy6 && sy == sy7 &&
           sg == sg1 && sg == sg2 && sg == sg3 && sg == sg4 && sg == sg5 && sg == sg6 && sg == sg7)
    return .fnPtr sy sg
  | _ => none

/-- Typed aligned load within subobject bounds; a scalar rejects `.undef` bytes, a struct/union is its bytes as they are. -/
def readTyped (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy) :
    Option Val := do
  let blk ← m.blocks b
  let ut := ty.unqual
  let sz := sizeofTy tags ut
  let al := alignofTy tags ut
  guard (sz > 0 && isAligned blk off al)
  let bs ← m.readBytes b off sub sz
  match ut with
  | .bool =>
    match bs with
    | [.byte x] => if x == 0 then some (.bool false) else if x == 1 then some (.bool true) else none
    | _ => none
  | .int k => (decodeInt k bs).map (.int k)
  | .flt k =>
    match k with
    | .f32 => (decodeInt .u32 bs).map fun bv => .flt ⟨.f32, UInt64.ofNat bv.toNat⟩
    | .f64 => (decodeInt .u64 bs).map fun bv => .flt ⟨.f64, UInt64.ofNat bv.toNat⟩
  | .ptr elem =>
    match ← decodePtr bs with
    | .null => some .null
    | .ptr pb po ps => some (.ptr pb po ps)
    | .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
    | _ => none
  | .fnPtr r ps va =>
    match ← decodePtr bs with
    | .null => some .null
    | .fnPtr sym sig => if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
    | _ => none
  | .structTy _ | .unionTy _ => some (.agg bs)
  | _ => none

def encodeVal (ty : CTy) (v : Val) : Option (List MemByte) :=
  match ty.unqual, v with
  | .bool, .bool x => some [.byte (if x then 1 else 0)]
  | .int k, .int k' bv => if h : k = k' then some (encodeInt k (h ▸ bv)) else none
  | .flt .f32, .flt ⟨.f32, bits⟩ => some (encodeInt .u32 (BitVec.ofNat 32 bits.toNat))
  | .flt .f64, .flt ⟨.f64, bits⟩ => some (encodeInt .u64 (BitVec.ofNat 64 bits.toNat))
  | .ptr _, .null => some encodeNull
  | .ptr _, .ptr pb po ps => some (encodePtr pb po ps)
  | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (encodeFnPtr sym sig) else none
  | .fnPtr _ _ _, .null => some encodeNull
  | .fnPtr r ps va, .fnPtr sym sig =>
    if sig.unqual == .fnPtr r ps va then some (encodeFnPtr sym sig) else none
  | .structTy _, .agg bs | .unionTy _, .agg bs => some bs
  | _, _ => none

/-- Typed aligned memory store within subobject bounds; rejects `const` types, read-only blocks and a wrong-size encoding. -/
def writeTyped (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy)
    (v : Val) : Option Mem := do
  guard (!ty.isConst)
  let blk ← m.blocks b
  guard (isAligned blk off (alignofTy tags ty.unqual))
  let bs ← encodeVal ty v
  guard (bs.length == sizeofTy tags ty.unqual)
  m.writeBytes b off sub bs

def readBitfield (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (fl : FieldLayout) : Option Val := do
  let (bs, bw) ← fl.bitOffset?; guard (bw > 0 && bw ≤ 64 && 0 ≤ off.toInt)
  let nBytes := (bs + bw + 7) / 8; guard (off.toInt.toNat + fl.offset + nBytes ≤ sub.hi)
  let raw ← m.readBytes b (Int64.ofInt (off.toInt + fl.offset)) sub nBytes
  let fullMask := ((1 <<< bw) - 1) <<< bs
  let rec acc (v sh : Nat) : List MemByte → Option Nat
    | [] => some v
    | mb :: r =>
      let req := (fullMask >>> sh) &&& 0xFF
      if req == 0 then acc v (sh + 8) r
      else match mb with
        | .byte x => acc (v ||| (x.toNat <<< sh)) (sh + 8) r
        | .bits km xv => if (km.toNat &&& req) == req then acc (v ||| ((xv.toNat &&& req) <<< sh)) (sh + 8) r else none
        | _ => none
  let u := ((← acc 0 0 raw) >>> bs) &&& ((1 <<< bw) - 1)
  match fl.ty.unqual with
  | .bool => some (.bool (u != 0))
  | .int k => some (.int k (BitVec.ofInt k.bits (if k.signed && ((u >>> (bw - 1)) &&& 1 == 1) then (u : Int) - (1 <<< bw : Int) else (u : Int))))
  | _ => none

def writeBitfield (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (fl : FieldLayout) (v : Val) : Option Mem := do
  guard (!fl.ty.isConst); let (bs, bw) ← fl.bitOffset?; guard (bw > 0 && bw ≤ 64 && 0 ≤ off.toInt)
  let nBytes := (bs + bw + 7) / 8; guard (off.toInt.toNat + fl.offset + nBytes ≤ sub.hi)
  let byteOff := Int64.ofInt (off.toInt + fl.offset); let raw ← m.readBytes b byteOff sub nBytes
  let rawVal : Nat ← match v with | .bool x => some (if x then 1 else 0) | .int _ bv => some bv.toNat | _ => none
  let (mask, shifted) := (((1 <<< bw) - 1) <<< bs, (rawVal &&& ((1 <<< bw) - 1)) <<< bs)
  m.writeBytes b byteOff sub ((List.range nBytes).map fun i =>
    let wMask := (mask >>> (8 * i)) &&& 0xFF
    let (oldK, oldV) : Nat × Nat := match raw[i]? with
      | some (MemByte.byte x) => (0xFF, x.toNat)
      | some (MemByte.bits km xv) => (km.toNat, xv.toNat)
      | _ => (0, 0)
    let newK := oldK ||| wMask
    let newV := (oldV &&& (0xFF - wMask)) ||| ((shifted >>> (8 * i)) &&& wMask)
    if newK == 0xFF then MemByte.byte (UInt8.ofNat newV)
    else MemByte.bits (UInt8.ofNat newK) (UInt8.ofNat newV))

/-- Static read-only NUL-terminated `.rodata` string literal block in memory. -/
def hasRoCStr (m : Mem) (b : BlockId) (bs : List UInt8) : Prop :=
  m.strPool bs = some b ∧
  ∃ blk, m.blocks b = some blk ∧ blk.perm = .ro ∧ blk.domain = .global ∧
    blk.size = bs.length + 1 ∧
    (∀ i, (hi : i < bs.length) → blk.bytes i = .byte (bs[i]'hi)) ∧
    blk.bytes bs.length = .byte 0

end Mem
end Semantics
