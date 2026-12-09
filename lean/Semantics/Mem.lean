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
  baseAddr : Nat
  byteArr : Array MemByte
  bytesLen : byteArr.size = size
  sizeLt : size < ptrDiffLimit
  alignPos : 0 < align
  basePos : 0 < baseAddr
  baseAligned : baseAddr % align = 0
  roRanges : List (Nat × Nat) := []

def Block.bytes (blk : Block) (i : Nat) : MemByte := blk.byteArr.getD i .undef

abbrev HiInv (arr : Array (Option Block)) (hi : Nat) : Prop :=
  ∀ i (h : i < arr.size) blk, arr[i] = some blk → blk.baseAddr + max 1 blk.size ≤ hi

structure Mem where
  blockArr : Array (Option Block)
  hiAddr : Nat := 4096
  hiAddrInv : HiInv blockArr hiAddr := by intro i h; simp at h
  stackDepth : Nat := 0
  maxStackDepth : Nat := 1024
  strPoolMap : Std.TreeMap (List UInt8) BlockId := {}

namespace Mem

def blocks (m : Mem) (b : BlockId) : Option Block := m.blockArr.getD b none
def nextBlock (m : Mem) : BlockId := m.blockArr.size
def strPool (m : Mem) (bs : List UInt8) : Option BlockId := m.strPoolMap[bs]?
theorem fresh (m : Mem) (b : BlockId) (hb : m.nextBlock ≤ b) : m.blocks b = none := by
  simp only [blocks, nextBlock, Array.getD] at hb ⊢; simp [Nat.not_lt.mpr hb]
def empty (maxStackDepth : Nat := 1024) : Mem := { blockArr := #[], maxStackDepth }
def fullSubObj (blk : Block) : SubObj := ⟨0, blk.size, Nat.zero_le _⟩

private theorem hiAddr_of_blocks {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks b = some blk) :
    blk.baseAddr + max 1 blk.size ≤ m.hiAddr := by
  simp only [blocks, Array.getD] at h
  split at h
  · exact m.hiAddrInv b ‹_› blk h
  · cases h

private theorem hiInv_setOpt {arr : Array (Option Block)} {hi bid : Nat} {v : Option Block}
    (hinv : HiInv arr hi) (hv : ∀ b, v = some b → b.baseAddr + max 1 b.size ≤ hi) :
    HiInv (arr.setIfInBounds bid v) hi := by
  intro i hi' blk hget
  have hi0 : i < arr.size := by simpa [Array.size_setIfInBounds] using hi'
  rw [Array.getElem_setIfInBounds] at hget
  · split at hget
    · exact hv blk hget
    · exact hinv i hi0 blk hget
  · exact hi0

/-- Check `[b, b + max 1 sz)` is non-null and pairwise disjoint from all live blocks in `m`. -/
def disjointAddr (m : Mem) (b sz : Nat) : Bool :=
  let sp := max 1 sz
  b > 0 && (m.hiAddr ≤ b || m.blockArr.all fun ob => match ob with
    | none => true | some blk => b + sp ≤ blk.baseAddr || blk.baseAddr + max 1 blk.size ≤ b)

def freshBase (m : Mem) (al : Nat) : Nat := al * ((max 4096 (m.hiAddr + 1) + al - 1) / al)

private theorem le_freshBase (m : Mem) {al : Nat} (hal : 0 < al) : max 4096 (m.hiAddr + 1) ≤ m.freshBase al := by
  unfold freshBase; have h1 := Nat.div_add_mod (max 4096 (m.hiAddr + 1) + al - 1) al; have h2 := Nat.mod_lt (max 4096 (m.hiAddr + 1) + al - 1) hal; omega

def pickBase (m : Mem) (cand : UInt64) (sz al : Nat) (hal : 0 < al) :
    { b : Nat // 0 < b ∧ b % al = 0 ∧ m.disjointAddr b sz = true } :=
  if h : 0 < cand.toNat ∧ cand.toNat % al = 0 ∧ m.disjointAddr cand.toNat sz = true then ⟨cand.toNat, h⟩
  else
    let fb := m.freshBase al
    have hge : max 4096 (m.hiAddr + 1) ≤ fb := le_freshBase m hal
    ⟨fb, by omega, Nat.mul_mod_right al _, by
      simp only [disjointAddr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨by omega, Or.inl (by omega)⟩⟩

def allocArr (m : Mem) (size align : Nat) (perm : Perm) (domain : AllocDomain) (baseAddr : Nat)
    (byteArr : Array MemByte) (hlen : byteArr.size = size) (hsz : size < ptrDiffLimit) (hal : 0 < align)
    (hpos : 0 < baseAddr) (hba : baseAddr % align = 0) (_hdisj : m.disjointAddr baseAddr size = true) : BlockId × Mem :=
  let blk : Block := { size, align, perm, domain, baseAddr, byteArr, bytesLen := hlen, sizeLt := hsz, alignPos := hal, basePos := hpos, baseAligned := hba }
  (m.blockArr.size, { m with
    blockArr := m.blockArr.push (some blk), hiAddr := max m.hiAddr (baseAddr + max 1 size)
    hiAddrInv := by
      intro i hi b hget; rw [Array.getElem_push] at hget; split at hget
      · exact Nat.le_trans (m.hiAddrInv i ‹_› b hget) (Nat.le_max_left _ _)
      · cases hget; exact Nat.le_max_right _ _ })

def alloc (m : Mem) (size align : Nat) (perm : Perm) (domain : AllocDomain) (baseAddr : Nat)
    (init : Nat → MemByte) (hsz : size < ptrDiffLimit) (hal : 0 < align) (hpos : 0 < baseAddr)
    (hba : baseAddr % align = 0) (hdisj : m.disjointAddr baseAddr size = true) : BlockId × Mem :=
  m.allocArr size align perm domain baseAddr (Array.ofFn (n := size) (fun i => init i.val)) Array.size_ofFn hsz hal hpos hba hdisj

def dropBlock (m : Mem) (bid : BlockId) : Mem :=
  { m with blockArr := m.blockArr.setIfInBounds bid none, hiAddrInv := hiInv_setOpt m.hiAddrInv (fun _ h => by cases h) }

def freeInDomain (m : Mem) (bid : BlockId) (expected : AllocDomain) : Option Mem :=
  match m.blocks bid with | some blk => if blk.domain == expected then some (m.dropBlock bid) else none | none => none

def freeStackArr (bids : List BlockId) (arr : Array (Option Block)) : Array (Option Block) :=
  bids.foldl (fun a bid => match a.getD bid none with
    | some blk => if blk.domain == .stack then a.setIfInBounds bid none else a | none => a) arr

private theorem hiInv_freeStackArr {bids : List BlockId} {arr : Array (Option Block)} {hi : Nat}
    (hinv : HiInv arr hi) : HiInv (freeStackArr bids arr) hi := by
  induction bids generalizing arr with
  | nil => exact hinv
  | cons bid rest ih =>
    apply ih
    cases h : arr.getD bid none with
    | none => simpa [h] using hinv
    | some blk =>
      cases hd : (blk.domain == .stack) with
      | false => simpa [h, hd] using hinv
      | true => simpa [h, hd] using hiInv_setOpt hinv (fun _ h0 => by cases h0)

def freeStack (m : Mem) (bids : List BlockId) : Mem :=
  { m with blockArr := freeStackArr bids m.blockArr, hiAddrInv := hiInv_freeStackArr m.hiAddrInv }

def constFieldRangesAux (tags : TypeEnv) : Nat → Nat → CTy → List (Nat × Nat)
  | 0, _, _ => []
  | _ + 1, off, .const_ t => [(off, off + sizeofTy tags t)]
  | n + 1, off, .array t k =>
    if t.hasConst then [(off, off + k * sizeofTy tags t)]
    else if k ≤ 64 then (List.range k).flatMap fun i => constFieldRangesAux tags n (off + i * sizeofTy tags t) t
    else []
  | n + 1, off, .structTy tag =>
    match lookupRecord? tags tag with
    | some r => r.fields.flatMap fun fl =>
      if fl.bitOffset?.isSome then []
      else if fl.ty.hasConst then [(off + fl.offset, off + fl.offset + sizeofTy tags fl.ty)]
      else constFieldRangesAux tags n (off + fl.offset) fl.ty
    | none => []
  | _, _, _ => []

def constFieldRanges (tags : TypeEnv) (off : Nat) (ty : CTy) : List (Nat × Nat) := constFieldRangesAux tags 8 off ty

def setPerm (m : Mem) (b : BlockId) (p : Perm) : Option Mem :=
  match h : m.blocks b with
  | none => none
  | some blk =>
    some { m with
      blockArr := m.blockArr.setIfInBounds b (some { blk with perm := p })
      hiAddrInv := hiInv_setOpt m.hiAddrInv (fun _ hx => by cases hx; simpa using hiAddr_of_blocks h) }

def sealConst (m : Mem) (tags : TypeEnv) (b : BlockId) (ty : CTy) : Option Mem :=
  match h : m.blocks b with
  | none => none
  | some blk =>
    let blk' : Block := if ty.hasConst then { blk with perm := .ro } else { blk with roRanges := constFieldRanges tags 0 ty }
    have hle : blk'.baseAddr + max 1 blk'.size ≤ m.hiAddr := by have h0 := hiAddr_of_blocks h; dsimp only [blk']; split <;> exact h0
    some { m with blockArr := m.blockArr.setIfInBounds b (some blk'), hiAddrInv := hiInv_setOpt m.hiAddrInv (fun _ hx => by cases hx; exact hle) }

def pushFrame (m : Mem) : Option Mem :=
  if m.stackDepth < m.maxStackDepth then some { m with stackDepth := m.stackDepth + 1 } else none
def popFrame (m : Mem) : Mem := { m with stackDepth := m.stackDepth - 1 }
def inSubBounds (blk : Block) (sub : SubObj) (off : Int64) (len : Nat) : Bool :=
  0 ≤ off.toInt && decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat + len ≤ sub.hi ∧ sub.hi ≤ blk.size)
def isAligned (blk : Block) (off : Int64) (align : Nat) : Bool :=
  0 ≤ off.toInt && align > 0 && decide ((blk.baseAddr + off.toInt.toNat) % align == 0)
def readBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) : Option (List MemByte) := do
  let blk ← m.blocks b; guard (inSubBounds blk sub off len)
  let base := off.toInt.toNat; return (List.range len).map fun i => blk.bytes (base + i)
def writeArr (arr : Array MemByte) (off : Nat) : List MemByte → Array MemByte
  | [] => arr | b :: rest => writeArr (arr.setIfInBounds off b) (off + 1) rest
theorem writeArr_size (arr : Array MemByte) (off : Nat) (bs : List MemByte) : (writeArr arr off bs).size = arr.size := by
  induction bs generalizing arr off with | nil => rfl | cons _ rest ih => simp [writeArr, ih]

def writeBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (bs : List MemByte) :
    Option Mem :=
  match m with
  | ⟨blockArr, hiAddr, hiAddrInv, stackDepth, maxStackDepth, strPoolMap⟩ =>
    match h : blockArr.getD b none with
    | none => none
    | some blk =>
      let base := off.toInt.toNat
      if blk.perm == .rw && inSubBounds blk sub off bs.length &&
          (blk.roRanges.isEmpty || blk.roRanges.all fun r => base + bs.length ≤ r.1 || r.2 ≤ base) then
        let arr0 := blockArr.setIfInBounds b none
        let blk' : Block := {
          blk with
          byteArr := writeArr blk.byteArr base bs
          bytesLen := (writeArr_size blk.byteArr base bs).trans blk.bytesLen
        }
        some ⟨arr0.setIfInBounds b (some blk'), hiAddr,
          hiInv_setOpt (hiInv_setOpt hiAddrInv (fun _ hx => by cases hx))
            (fun _ hx => by cases hx; simpa [blk'] using hiAddr_of_blocks (m := ⟨blockArr, hiAddr, hiAddrInv, stackDepth, maxStackDepth, strPoolMap⟩) h),
          stackDepth, maxStackDepth, strPoolMap⟩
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
  (List.range k.bytes).map fun i => MemByte.byte (UInt8.ofNat ((v.toNat >>> (8 * i)) % 256))
def decodeInt (k : IntKind) (bs : List MemByte) : Option (BitVec k.bits) := do
  guard (bs.length == k.bytes)
  let rec go (acc shift : Nat) : List MemByte → Option Nat
    | [] => some acc | .byte b :: rest => go (acc ||| (b.toNat <<< shift)) (shift + 8) rest | _ => none
  return BitVec.ofNat k.bits (← go 0 0 bs)
def encodePtr (b : BlockId) (off : Int64) (sub : SubObj) : List MemByte :=
  (List.range 8).map fun i => if h : i < 8 then MemByte.ptrFrag b off sub ⟨i, h⟩ else MemByte.undef
def encodeFnPtr (sym : SymRef) (sig : CTy) : List MemByte :=
  (List.range 8).map fun i => if h : i < 8 then MemByte.fnFrag sym sig ⟨i, h⟩ else MemByte.undef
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

/-- Typed aligned load within subobject bounds; rejects `.undef` for scalars, preserves bytes for structs/unions. -/
def readTyped (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy) : Option Val := do
  let blk ← m.blocks b; let ut := ty.unqual; let sz := sizeofTy tags ut; let al := alignofTy tags ut
  guard (sz > 0 && isAligned blk off al); let bs ← m.readBytes b off sub sz
  match ut with
  | .bool => match bs with | [.byte 0] => some (.bool false) | [.byte 1] => some (.bool true) | _ => none
  | .int k => (decodeInt k bs).map (.int k)
  | .flt .f32 => (decodeInt .u32 bs).map fun bv => .flt ⟨.f32, UInt64.ofNat bv.toNat⟩
  | .flt .f64 => (decodeInt .u64 bs).map fun bv => .flt ⟨.f64, UInt64.ofNat bv.toNat⟩
  | .ptr elem => match ← decodePtr bs with
    | .null => some .null | .ptr pb po ps => some (.ptr pb po ps)
    | .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none | _ => none
  | .fnPtr r ps va => match ← decodePtr bs with
    | .null => some .null | .fnPtr sym sig => if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none | _ => none
  | .structTy _ | .unionTy _ => some (.agg bs)
  | _ => none

def encodeVal (ty : CTy) (v : Val) : Option (List MemByte) :=
  match ty.unqual, v with
  | .bool, .bool x => some [.byte (if x then 1 else 0)]
  | .int k, .int k' bv => if h : k = k' then some (encodeInt k (h ▸ bv)) else none
  | .flt .f32, .flt ⟨.f32, bits⟩ => some (encodeInt .u32 (BitVec.ofNat 32 bits.toNat))
  | .flt .f64, .flt ⟨.f64, bits⟩ => some (encodeInt .u64 (BitVec.ofNat 64 bits.toNat))
  | .ptr _, .null | .fnPtr _ _ _, .null => some encodeNull
  | .ptr _, .ptr pb po ps => some (encodePtr pb po ps)
  | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (encodeFnPtr sym sig) else none
  | .fnPtr r ps va, .fnPtr sym sig => if sig.unqual == .fnPtr r ps va then some (encodeFnPtr sym sig) else none
  | .structTy _, .agg bs | .unionTy _, .agg bs => some bs
  | _, _ => none

/-- Typed aligned memory store within subobject bounds; rejects `const` types, read-only blocks and wrong-size encoding. -/
def writeTyped (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy) (v : Val) : Option Mem := do
  guard (!ty.isConst); let blk ← m.blocks b; guard (isAligned blk off (alignofTy tags ty.unqual))
  let bs ← encodeVal ty v; guard (bs.length == sizeofTy tags ty.unqual); m.writeBytes b off sub bs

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
