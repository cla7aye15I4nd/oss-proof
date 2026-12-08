import Std.Data.HashMap
import Semantics.Exec

/-!
# High-Speed Indexed CLI Executor (`Semantics.CliExec`)

Executes large linked multi-TU `Core.Program` binaries (such as the full 235-TU
Profile-0 `curl` CLI) at native speed using `Std.HashMap`-indexed blocks and
`Array MemByte` storage.

Zero TCB LOC (not in `tcbFiles`; never imported by `Logic/` or `Spec/`).
Note: This is an extended CLI differential-testing engine, NOT the minimal TCB
`Semantics.Step` used by `Logic.Soundness.Adequacy`. Beyond `Semantics.Step`, it
adds:
- `Std.HashMap`-backed `FastMem` with strictly disjoint 4096-byte guard-paged `baseAddr`s;
- `va_list` (`va_start`/`va_arg`/`va_copy`/`va_end`), struct/union by-value copies;
- C11 §6.7.2.1p16 union-member pointer interconvertibility & C89 heap flexible-array tail;
- PNVI live-block roundtrip on explicit 64-bit int-to-pointer casts (`CURL_UNCONST`);
- Profile-0 POSIX/libc CLI runtime (`argc`/`argv`, stdio, virtual files, offline sockets).
Parity with `Semantics.Exec` on standalone Core-IR tests is cross-checked directly.
-/

namespace Semantics.CliExec

open Core Semantics

private instance : Hashable SymRef where
  hash s := mixHash (hash s.tu?) (hash s.name)

/-! ## Fast Indexed Memory & Program -/

structure FastBlock where
  size : Nat
  align : Nat
  perm : Perm
  domain : AllocDomain
  baseAddr : UInt64
  bytes : Array MemByte
  deriving Inhabited

structure FastMem where
  blocks : Std.HashMap BlockId FastBlock := {}
  /-- Block 0 is reserved as the non-live sentinel for integer-to-pointer casts (e.g. `(int*)1`, `MAP_FAILED`). -/
  nextBlock : BlockId := 1
  nextBaseAddr : Nat := 4096
  stackDepth : Nat := 0
  maxStackDepth : Nat := 512
  strPool : Std.HashMap (List UInt8) BlockId := {}

def FastMem.fullSubObj (blk : FastBlock) : SubObj :=
  ⟨0, blk.size, Nat.zero_le _⟩

def FastMem.inSubBounds (blk : FastBlock) (sub : SubObj) (off : Int64) (n : Nat) : Bool :=
  0 ≤ off.toInt &&
  decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat + n ≤ sub.hi ∧ sub.hi ≤ blk.size)

def FastMem.isAligned (blk : FastBlock) (off : Int64) (align : Nat) : Bool :=
  align > 0 && 0 ≤ off.toInt && ((blk.baseAddr.toNat + off.toInt.toNat) % align == 0)

def FastMem.alloc (m : FastMem) (size align : Nat) (perm : Perm) (dom : AllocDomain)
    (init : Nat → MemByte) : BlockId × FastMem :=
  let bid := m.nextBlock
  let effAl := max 4096 align
  let alignedBase := ((m.nextBaseAddr + effAl - 1) / effAl) * effAl
  let nextBase := ((alignedBase + size + 4095) / 4096 + 1) * 4096
  let ba : UInt64 := UInt64.ofNat alignedBase
  let bytes : Array MemByte := Array.ofFn (n := size) (fun i => init i.val)
  let blk : FastBlock := { size, align := max 1 align, perm, domain := dom, baseAddr := ba, bytes }
  (bid, { m with blocks := m.blocks.insert bid blk, nextBlock := bid + 1, nextBaseAddr := nextBase })

def FastMem.allocBytes (m : FastMem) (align : Nat) (perm : Perm) (dom : AllocDomain)
    (bs : Array MemByte) : BlockId × FastMem :=
  let bid := m.nextBlock
  let effAl := max 4096 align
  let alignedBase := ((m.nextBaseAddr + effAl - 1) / effAl) * effAl
  let nextBase := ((alignedBase + bs.size + 4095) / 4096 + 1) * 4096
  let ba : UInt64 := UInt64.ofNat alignedBase
  let blk : FastBlock := { size := bs.size, align := max 1 align, perm, domain := dom, baseAddr := ba, bytes := bs }
  (bid, { m with blocks := m.blocks.insert bid blk, nextBlock := bid + 1, nextBaseAddr := nextBase })

def FastMem.freeInDomain (m : FastMem) (b : BlockId) (dom : AllocDomain) : Option FastMem :=
  match m.blocks.get? b with
  | some blk =>
    if blk.domain == dom then some { m with blocks := m.blocks.erase b } else none
  | none => none

def FastMem.freeStack (m : FastMem) (blks : List BlockId) : FastMem :=
  blks.foldl (fun acc b =>
    match acc.blocks.get? b with
    | some blk => if blk.domain == .stack then { acc with blocks := acc.blocks.erase b } else acc
    | none => acc) m

def FastMem.pushFrame (m : FastMem) : Option FastMem :=
  if m.stackDepth + 1 ≤ m.maxStackDepth then some { m with stackDepth := m.stackDepth + 1 } else none

def FastMem.popFrame (m : FastMem) : FastMem :=
  { m with stackDepth := m.stackDepth - 1 }

def FastMem.readBytes (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (n : Nat) : Option (List MemByte) := do
  let blk ← m.blocks.get? b
  guard (FastMem.inSubBounds blk sub off n)
  let base := off.toInt.toNat
  let mut acc : Array MemByte := Array.mkEmpty n
  for i in [0:n] do
    acc := acc.push (blk.bytes[base + i]!)
  return acc.toList

def FastMem.writeBytes (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (bs : List MemByte) : Option FastMem := do
  let blk ← m.blocks.get? b
  guard (blk.perm == .rw)
  guard (FastMem.inSubBounds blk sub off bs.length)
  let base := off.toInt.toNat
  let mut arr := blk.bytes
  let mut idx := 0
  for byte in bs do
    arr := arr.set! (base + idx) byte
    idx := idx + 1
  return { m with blocks := m.blocks.insert b { blk with bytes := arr } }

def FastMem.strlenAt (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat :=
  match m.blocks.get? b with
  | none => none
  | some blk =>
    if off.toInt < 0 || !(decide (sub.lo ≤ off.toInt.toNat ∧ sub.hi ≤ blk.size)) then none
    else
      let base := off.toInt.toNat
      let limit := sub.hi - base
      let rec go (i : Nat) : Option Nat :=
        if i ≥ limit then none
        else match blk.bytes[base + i]! with
          | .byte 0 => some i
          | .byte _ => go (i + 1)
          | _ => none
      termination_by limit - i
      go 0

def FastMem.readCStr (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) : Option (List UInt8) := do
  let len ← m.strlenAt b off sub
  let raw ← m.readBytes b off sub len
  OS.allConcreteBytes raw

def FastMem.readCStrString (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) : Option String := do
  let bs ← m.readCStr b off sub
  return String.fromUTF8! (ByteArray.mk bs.toArray)

def FastMem.allocCStr (m : FastMem) (perm : Perm) (dom : AllocDomain) (bs : List UInt8) : BlockId × FastMem :=
  let arr := (bs.map MemByte.byte).toArray.push (.byte 0)
  m.allocBytes 1 perm dom arr

def FastMem.allocString (m : FastMem) (perm : Perm) (dom : AllocDomain) (s : String) : BlockId × FastMem :=
  m.allocCStr perm dom s.toUTF8.toList

private def bytesToNatLE (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => (acc <<< 8) ||| b.toNat) 0

private def natToBytesLE (n : Nat) (v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF)

private def decodeValFast (ut : CTy) (bs : List MemByte) : Option Val :=
  match ut with
  | .bool =>
    match bs with
    | [.byte x] => if x == 0 then some (.bool false) else if x == 1 then some (.bool true) else none
    | _ => none
  | .int k => (Mem.decodeInt k bs).map (.int k)
  | .flt k =>
    match k with
    | .f32 => (Mem.decodeInt .u32 bs).map fun bv => .flt ⟨.f32, UInt64.ofNat bv.toNat⟩
    | .f64 => (Mem.decodeInt .u64 bs).map fun bv => .flt ⟨.f64, UInt64.ofNat bv.toNat⟩
  | .ptr elem => do
    match ← Mem.decodePtr bs with
    | .null => some .null
    | .ptr pb po ps => some (.ptr pb po ps)
    | .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
    | _ => none
  | .fnPtr r ps va => do
    match ← Mem.decodePtr bs with
    | .null => some .null
    | .fnPtr sym sig => if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
    | _ => none
  | _ => none

def FastMem.readTyped (tags : TypeEnv) (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy) : Option Val := do
  let blk ← m.blocks.get? b
  let ut := ty.unqual
  let sz := sizeofTy tags ut
  let al := alignofTy tags ut
  guard (sz > 0)
  guard (FastMem.isAligned blk off al)
  let raw ← m.readBytes b off sub sz
  decodeValFast ut raw

def FastMem.writeTyped (tags : TypeEnv) (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (ty : CTy) (v : Val) : Option FastMem := do
  let blk ← m.blocks.get? b
  guard (!ty.isConst)
  let ut := ty.unqual
  let al := alignofTy tags ut
  guard (FastMem.isAligned blk off al)
  let raw ← Mem.encodeVal ut v
  m.writeBytes b off sub raw

def FastMem.readBitfield (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (fl : FieldLayout) : Option Val := do
  let (bitStart, width) ← fl.bitOffset?
  let ut := fl.ty.unqual
  let byteSpan := (bitStart + width + 7) / 8
  guard (width > 0 && byteSpan > 0)
  let fieldOff : Int64 := Int64.ofInt (off.toInt + fl.offset)
  let raw ← m.readBytes b fieldOff sub byteSpan
  let bs ← OS.allConcreteBytes raw
  let rawNat : Nat := bytesToNatLE bs
  let masked : Nat := (rawNat >>> bitStart) &&& ((1 <<< width) - 1)
  match ut with
  | .bool => some (.bool (masked != 0))
  | .int k =>
    if k.signed && width > 0 && ((masked >>> (width - 1)) &&& 1 == 1) then
      let signedVal : Int := (masked : Int) - (1 <<< width : Int)
      some (.int k (BitVec.ofInt k.bits signedVal))
    else
      some (.int k (BitVec.ofNat k.bits masked))
  | _ => none

def FastMem.writeBitfield (m : FastMem) (b : BlockId) (off : Int64) (sub : SubObj) (fl : FieldLayout) (v : Val) : Option FastMem := do
  let (bitStart, width) ← fl.bitOffset?
  guard (!fl.ty.isConst)
  let ut := fl.ty.unqual
  let byteSpan := (bitStart + width + 7) / 8
  guard (width > 0 && byteSpan > 0)
  let fieldOff : Int64 := Int64.ofInt (off.toInt + fl.offset)
  let raw ← m.readBytes b fieldOff sub byteSpan
  let curNat : Nat := bytesToNatLE (raw.map fun | .byte c => c | _ => 0)
  let valNat : Nat ← match ut, v with
    | .bool, .bool bv => some (if bv then 1 else 0)
    | .int _, .int _ bv => some bv.toNat
    | _, _ => none
  let mask : Nat := ((1 <<< width) - 1) <<< bitStart
  let newNat : Nat := (curNat &&& ((((1 <<< (byteSpan * 8)) - 1)) ^^^ mask)) ||| ((valNat &&& ((1 <<< width) - 1)) <<< bitStart)
  let newBytes : List MemByte := (natToBytesLE byteSpan newNat).map MemByte.byte
  m.writeBytes b fieldOff sub newBytes

def memBytesConcreteFast (m : FastMem) : List MemByte → Option (List UInt8)
  | [] => some []
  | .byte b :: rest => return b :: (← memBytesConcreteFast m rest)
  | .ptrFrag bid off _ idx :: rest => do
    let blk ← m.blocks.get? bid
    let addr : Nat := ((blk.baseAddr.toNat : Int) + off.toInt).toNat
    return UInt8.ofNat ((addr >>> (8 * idx.val)) &&& 0xFF) :: (← memBytesConcreteFast m rest)
  | _ => none

def FastMem.liveOrNull (m : FastMem) (v : Val) : Bool :=
  match v with
  | .null => true
  | .ptr b o s => match m.blocks.get? b with
    | some blk => decide (0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size)
    | none => false
  | _ => false

/-! ## Indexed Program & Pure Expression Evaluation -/

structure IndexedProg where
  prog : Program
  tagMap : Std.HashMap String RecordLayout
  fnMap : Std.HashMap SymRef FnDef
  extProtoMap : Std.HashMap String FnProto
  globalMap : Std.HashMap SymRef (BlockId × CTy)

partial def IndexedProg.sizeofTy (ip : IndexedProg) (ty : CTy) : Nat :=
  match ty.unqual with
  | .structTy t | .unionTy t =>
    match ip.tagMap.get? t with
    | some r => r.size
    | none => 0
  | .array elem n => n * ip.sizeofTy elem
  | other => Core.sizeofTy [] other

partial def IndexedProg.alignofTy (ip : IndexedProg) (ty : CTy) : Nat :=
  match ty.unqual with
  | .structTy t | .unionTy t =>
    match ip.tagMap.get? t with
    | some r => r.align
    | none => 1
  | .array elem _ => ip.alignofTy elem
  | other => Core.alignofTy [] other

def IndexedProg.fieldLayout? (ip : IndexedProg) (tag fld : String) : Option FieldLayout := do
  let r ← ip.tagMap.get? tag
  r.fields.find? (·.name == fld)

private def ctyCallCompat (a b : CTy) : Bool :=
  match a.unqual, b.unqual with
  | .void, .void => true
  | .bool, .bool => true
  | .int k1, .int k2 => k1 == k2
  | .flt k1, .flt k2 => k1 == k2
  | .ptr _, .ptr _ => true
  | .fnPtr _ _ _, .fnPtr _ _ _ => true
  | .structTy t1, .structTy t2 => t1 == t2
  | .unionTy t1, .unionTy t2 => t1 == t2
  | _, _ => false

/-- Check call-site function-pointer signature compatibility against callee definition/prototype. -/
private def fnSigCompat (sig calleeSig : CTy) : Bool :=
  match sig.unqual, calleeSig.unqual with
  | .fnPtr r1 ps1 va1, .fnPtr r2 ps2 va2 =>
    va1 == va2 && ps1.length == ps2.length &&
    ctyCallCompat r1 r2 &&
    (ps1.zip ps2).all (fun (p1, p2) => ctyCallCompat p1 p2)
  | _, _ => false

def evalCastFast (m : FastMem) (target : CTy) (v : Val) (allowIntToPtr : Bool := false) : Option Val :=
  match target.unqual, v with
  | .int k, .ptr b o _ =>
    if allowIntToPtr && k.bits == 64 then
      if b == 0 then some (Eval.ofIntCast k o.toInt)
      else do
        let blk ← m.blocks.get? b
        return Eval.ofIntCast k ((blk.baseAddr.toNat : Int) + o.toInt)
    else none
  | .ptr _, .int k bv =>
    if bv.toNat == 0 then some .null
    else if allowIntToPtr then
      let rawInt := if k.signed then bv.toInt else (bv.toNat : Int)
      let foundLive :=
        if k.bits == 64 then
          let addr := bv.toNat
          m.blocks.fold (init := none) fun acc bid blk =>
            match acc with
            | some _ => acc
            | none =>
              let ba := blk.baseAddr.toNat
              if ba ≤ addr && addr ≤ ba + blk.size then
                some (.ptr bid (Int64.ofInt ((addr - ba : Nat) : Int)) (FastMem.fullSubObj blk))
              else none
        else none
      match foundLive with
      | some p => some p
      | none =>
        -- C11 §6.3.2.3p5: integer-to-pointer conversion yields a non-dereferenceable sentinel
        -- (block 0 is never allocated, so load/store/ptrAdd/free trap immediately while `_Bool`/`== NULL` work).
        some (.ptr 0 (Int64.ofInt rawInt) ⟨0, 0, Nat.zero_le _⟩)
    else none
  | .fnPtr r ps va, .fnPtr sym _ =>
    -- C11 §6.3.2.3p8: converting a function pointer to another fn-ptr type is valid;
    -- calling through an incompatible type is checked at call site via `fnSigCompat`.
    some (.fnPtr sym (.fnPtr r ps va))
  | .structTy _, .ptr b o s | .unionTy _, .ptr b o s =>
    some (.ptr b o s)
  | _, _ => Eval.evalCast target v

private def coerceArgFast (m : FastMem) (t : CTy) (v : Val) : Option Val :=
  match t.unqual, v with
  | .int _, .flt _ | .bool, .flt _ | .flt _, .int _ _ | .flt _, .bool _ => none
  | _, _ => evalCastFast m t v

private def coerceArgsFast (m : FastMem) (paramTys : List CTy) (variadic : Bool) (args : List Val) : Option (List Val) :=
  if variadic then
    if paramTys.length ≤ args.length then do
      let fixed ← (paramTys.zip (args.take paramTys.length)).mapM fun (t, v) => coerceArgFast m t v
      return fixed ++ args.drop paramTys.length
    else none
  else if args.length == paramTys.length then
    (paramTys.zip args).mapM fun (t, v) => coerceArgFast m t v
  else none

private def bindFastParams (ip : IndexedProg) (m : FastMem)
    (params : List (String × CTy)) (vals : List Val)
    (locs : Std.HashMap String Val) (addr : Std.HashMap String (BlockId × CTy))
    (blks : List BlockId) :
    Option (Std.HashMap String Val × Std.HashMap String (BlockId × CTy) × List BlockId × FastMem) :=
  match params, vals with
  | [], [] => some (locs, addr, blks, m)
  | (pn, pty) :: ps, pv :: vs =>
    match pty.unqual, pv with
    | .structTy _, .ptr sb so ssub | .unionTy _, .ptr sb so ssub => do
      let sz := ip.sizeofTy pty.unqual
      let al := max 1 (ip.alignofTy pty.unqual)
      let raw ← m.readBytes sb so ssub sz
      let (pb, m') := m.allocBytes al .rw .stack raw.toArray
      let sv := Val.ptr pb 0 ⟨0, sz, Nat.zero_le _⟩
      bindFastParams ip m' ps vs (locs.insert pn sv) (addr.insert pn (pb, pty)) (pb :: blks)
    | _, _ =>
      bindFastParams ip m ps vs (locs.insert pn pv) addr blks
  | _, _ => none

def evalPtrAddFast (pol : SemPolicy) (ip : IndexedProg) (m : FastMem) (p : Val) (elemTy : CTy) (idx : Int) : Option Val :=
  if idx == 0 && pol.allowC2yZeroLen then
    match p with
    | .null => some .null
    | .ptr b o s =>
      match m.blocks.get? b with
      | some blk =>
        if 0 ≤ o.toInt && decide (s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size)
        then some (.ptr b o s) else none
      | none => none
    | _ => none
  else match p with
    | .ptr b off sub => do
      let blk ← m.blocks.get? b
      let elemSz : Int := max 1 (ip.sizeofTy elemTy)
      let newOff := off.toInt + idx * elemSz
      guard (0 ≤ newOff && decide (sub.lo ≤ newOff.toNat ∧ newOff.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size))
      return .ptr b (Int64.ofInt newOff) sub
    | _ => none

def evalPtrCmpFast (pol : SemPolicy) (m : FastMem) (op : BinOp) (v1 v2 : Val) : Option Val :=
  let eqVal (b : Bool) : Option Val := match op with
    | .eq => some (.int .i32 (if b then 1 else 0))
    | .ne => some (.int .i32 (if b then 0 else 1))
    | _ => none
  match v1, v2 with
  | .null, .null => eqVal true
  | .fnPtr s1 _, .fnPtr s2 _ => eqVal (s1 == s2)
  | .fnPtr _ _, .null | .null, .fnPtr _ _ => eqVal false
  | .ptr b1 o1 _, .ptr b2 o2 _ => do
    if b1 == 0 && b2 == 0 then
      match op with
      | .eq => some (.int .i32 (if o1 == o2 then 1 else 0))
      | .ne => some (.int .i32 (if o1 != o2 then 1 else 0))
      | _ => none
    else
      if pol.strictPtrEqLiveness then
        guard ((m.blocks.get? b1).isSome && (m.blocks.get? b2).isSome)
      match op with
      | .eq => some (.int .i32 (if b1 == b2 && o1 == o2 then 1 else 0))
      | .ne => some (.int .i32 (if !(b1 == b2 && o1 == o2) then 1 else 0))
      | .lt | .le | .gt | .ge => do
        guard (b1 == b2)
        let b := match op with
          | .lt => decide (o1.toInt < o2.toInt) | .le => decide (o1.toInt ≤ o2.toInt)
          | .gt => decide (o1.toInt > o2.toInt) | _ => decide (o1.toInt ≥ o2.toInt)
        return .int .i32 (if b then 1 else 0)
      | _ => none
  | .ptr b _ _, .null | .null, .ptr b _ _ =>
    if b == 0 then eqVal false
    else if pol.strictPtrEqLiveness then
      if (m.blocks.get? b).isNone then none else eqVal false
    else eqVal false
  | _, _ => none

def evalExprFast (pol : SemPolicy) (ip : IndexedProg)
    (locals : Std.HashMap String Val)
    (addrLocals : Std.HashMap String (BlockId × CTy))
    (m : FastMem) : Expr → Option Val
  | .intLit k v => Eval.ofIntExact k v
  | .fltLit k bits => some (.flt ⟨k, bits⟩)
  | .nullPtr _ => some .null
  | .var name ty =>
    match locals.get? name with
    | some v => some v
    | none =>
      match ty.unqual, addrLocals.get? name with
      | .structTy _, some (b, _) | .unionTy _, some (b, _) =>
        (m.blocks.get? b).map fun blk => .ptr b 0 (FastMem.fullSubObj blk)
      | _, _ => none
  | .addrOfLocal name _ => do
    let (b, _) ← addrLocals.get? name
    let blk ← m.blocks.get? b
    return .ptr b 0 (FastMem.fullSubObj blk)
  | .addrOfGlobal sym _ => do
    let (b, _) ← ip.globalMap.get? sym
    let blk ← m.blocks.get? b
    return .ptr b 0 (FastMem.fullSubObj blk)
  | .addrOfFn sym ret ps va => some (.fnPtr sym (.fnPtr ret ps va))
  | .strLit bs => do
    let b ← m.strPool.get? bs
    let blk ← m.blocks.get? b
    return .ptr b 0 (FastMem.fullSubObj blk)
  | .unary op a _ => do
    let v ← evalExprFast pol ip locals addrLocals m a
    match op with
    | .neg => match v with
      | .flt f => some (.flt f.neg)
      | _ => do let (k, iv) ← Eval.valAsInt? v; Eval.ofIntExact k.promote (-iv)
    | .bitNot => do
      let (k, iv) ← Eval.valAsInt? v
      let k' := k.promote
      return .int k' (~~~(BitVec.ofInt k'.bits iv))
    | .logNot => do let b ← Eval.isTruthy v; return .int .i32 (if b then 0 else 1)
  | .binary op l r _ => do
    let v1 ← evalExprFast pol ip locals addrLocals m l
    let v2 ← evalExprFast pol ip locals addrLocals m r
    match v1, v2 with
    | .flt f1, .flt f2 => Eval.evalFloatBinary op f1 f2
    | .ptr _ _ _, _ | _, .ptr _ _ _ | .null, _ | _, .null | .fnPtr _ _, _ | _, .fnPtr _ _ =>
      evalPtrCmpFast pol m op v1 v2
    | _, _ => Eval.evalIntBinary op v1 v2
  | .ptrAdd base elemTy idx => do
    let p ← evalExprFast pol ip locals addrLocals m base
    let iv ← evalExprFast pol ip locals addrLocals m idx
    let (_, n) ← Eval.valAsInt? iv
    evalPtrAddFast pol ip m p elemTy n
  | .ptrDiff l r elemTy => do
    let v1 ← evalExprFast pol ip locals addrLocals m l
    let v2 ← evalExprFast pol ip locals addrLocals m r
    match v1, v2 with
    | .ptr b1 o1 _, .ptr b2 o2 _ => do
      guard (b1 == b2)
      let elemSz : Int := max 1 (ip.sizeofTy elemTy)
      let diff := (o1.toInt - o2.toInt) / elemSz
      Eval.ofIntExact .i64 diff
    | _, _ => none
  | .fieldAddr base tag fld => do
    let p ← evalExprFast pol ip locals addrLocals m base
    let r ← ip.tagMap.get? tag
    let fl ← r.fields.find? (·.name == fld)
    guard fl.bitOffset?.isNone
    match p with
    | .ptr b off sub => do
      let blk ← m.blocks.get? b
      let fsz := ip.sizeofTy fl.ty
      let newOff := off.toInt + fl.offset
      guard (0 ≤ newOff && decide (sub.lo ≤ newOff.toNat ∧ newOff.toNat + fsz ≤ sub.hi ∧ sub.hi ≤ blk.size))
      let isLastField := !r.isUnion && r.fields.getLast?.map (·.name) == some fld
      let isFlex := isLastField && match fl.ty.unqual with
        | .array _ 0 => true
        | .array _ 1 => blk.domain == .libcHeap
        | _ => false
      -- C11 §6.7.2.1p16: pointer to a union member converts back to the union / sibling members
      let hi := if r.isUnion || isFlex then sub.hi else newOff.toNat + fsz
      if h : newOff.toNat ≤ hi then
        return .ptr b (Int64.ofInt newOff) ⟨newOff.toNat, hi, h⟩
      else none
    | _ => none
  | .cast target a => do
    let v ← evalExprFast pol ip locals addrLocals m a
    evalCastFast m target v (allowIntToPtr := true)
  | .vaArg _ _ => none

/-! ## CLI OS State, Streams, Files & Virtual Environment -/

structure CliStream where
  fd : Int32
  path? : Option String := none
  data : ByteArray := ByteArray.empty
  pos : Nat := 0
  writable : Bool := false
  eof : Bool := false
  err : Bool := false
  stdKind : Option Nat := none -- 0=stdin, 1=stdout, 2=stderr

structure CliConfig where
  argv : List String
  envVars : List (String × String) := [("HOME", "/tmp/curl_empty_home"), ("LC_ALL", "C"), ("PATH", "/usr/bin:/bin")]
  roFiles : List (String × ByteArray) := []
  validDirs : List String := ["/tmp"]
  stdinData : ByteArray := ByteArray.empty

structure CliOS where
  errnoBlk : BlockId
  openFds : List Int32 := [0, 1, 2]
  nextFd : Int32 := 3
  streams : Std.HashMap BlockId CliStream := {}
  fdToStream : Std.HashMap Int32 BlockId := {}
  stdoutBuf : ByteArray := ByteArray.empty
  stderrBuf : ByteArray := ByteArray.empty
  roFiles : Std.HashMap String ByteArray := {}
  writtenFiles : Std.HashMap String ByteArray := {}
  validDirs : List String := []
  envVars : Std.HashMap String String := {}
  envCache : Std.HashMap String BlockId := {}
  vaLists : Std.HashMap BlockId (List Val) := {}
  sockFds : Std.HashMap Int32 Bool := {}

private def setErrno (m : FastMem) (os : CliOS) (code : Int32) : FastMem :=
  match m.writeTyped [] os.errnoBlk 0 ⟨0, 4, by decide⟩ (.int .i32) (.int .i32 (BitVec.ofInt 32 code.toInt)) with
  | some m' => m'
  | none => m

private def dirnameOf (p : String) : String :=
  match p.revFind? (· == '/') with
  | some pos => p.extract p.startPos pos
  | none => "."

private def canCreateFile (os : CliOS) (path : String) : Bool :=
  let dir := dirnameOf path
  os.validDirs.any (fun d => dir == d)

private def writeStreamBytes (os : CliOS) (sblk : BlockId) (bs : ByteArray) : Option CliOS := do
  let st ← os.streams.get? sblk
  guard st.writable
  match st.stdKind with
  | some 1 => return { os with stdoutBuf := os.stdoutBuf ++ bs }
  | some 2 => return { os with stderrBuf := os.stderrBuf ++ bs }
  | _ =>
    let newData := st.data ++ bs
    let st' := { st with data := newData, pos := newData.size }
    let wf := match st.path? with
      | some p => os.writtenFiles.insert p newData
      | none => os.writtenFiles
    return { os with streams := os.streams.insert sblk st', writtenFiles := wf }

private def asciiLower (c : UInt8) : UInt8 :=
  if c ≥ 65 && c ≤ 90 then c + 32 else c

private def cmpBytesCase : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | x :: xs, y :: ys =>
    let lx := asciiLower x; let ly := asciiLower y
    if lx == ly then cmpBytesCase xs ys else if lx < ly then -1 else 1
  | [], _ :: _ => -1
  | _ :: _, [] => 1

private def findSublist? (hay needle : List UInt8) : Option Nat :=
  if needle.isEmpty then some 0
  else
    let rec go (idx : Nat) : List UInt8 → Option Nat
      | [] => none
      | h :: t =>
        if (h :: t).take needle.length == needle then some idx
        else go (idx + 1) t
    go 0 hay

/-! ## Fast Frame & Stepping -/

inductive FastCont where
  | stmt (s : Stmt)
  | loop (cond : Expr) (body : Stmt)
  | switchBreak
  | exitScope (blks : List BlockId) (names : List String)
      (prevLoc : Std.HashMap String Val)
      (prevAddr : Std.HashMap String (BlockId × CTy))
      (prevTys : Std.HashMap String CTy)

structure FastFrame where
  fnSym : SymRef
  retTy : CTy
  localTys : Std.HashMap String CTy
  locals : Std.HashMap String Val
  addrLocals : Std.HashMap String (BlockId × CTy)
  stackBlks : List BlockId
  vaArgs : List Val
  retDst? : Option String
  rest : List FastCont

private def restoreFastLocals (names : List String)
    (prev : Std.HashMap String Val) (cur : Std.HashMap String Val) : Std.HashMap String Val :=
  names.foldl (fun acc n =>
    match prev.get? n with
    | some v => acc.insert n v
    | none => acc.erase n) cur

private def setFastLocal (m : FastMem) (ltys : Std.HashMap String CTy) (locs : Std.HashMap String Val)
    (name : String) (v : Val) : Option (Std.HashMap String Val) := do
  let ty ← ltys.get? name
  let v' ← evalCastFast m ty v
  return locs.insert name v'

private def allocFastLocals (ip : IndexedProg) (m : FastMem) (decls : List LocalDecl)
    (addr : Std.HashMap String (BlockId × CTy)) (blks : List BlockId) :
    Option (Std.HashMap String (BlockId × CTy) × List BlockId × FastMem) :=
  match decls with
  | [] => some (addr, blks, m)
  | d :: ds =>
    if d.isAddressTaken then
      let sz := max 1 (ip.sizeofTy d.ty)
      let al := max 1 (ip.alignofTy d.ty)
      let (bid, m') := m.alloc sz al .rw .stack (fun _ => .undef)
      allocFastLocals ip m' ds (addr.insert d.name (bid, d.ty)) (bid :: blks)
    else
      allocFastLocals ip m ds addr blks

private def unwindBreakFast (ks : List FastCont) (locs : Std.HashMap String Val)
    (addr : Std.HashMap String (BlockId × CTy)) (tys : Std.HashMap String CTy) :
    Option (List FastCont × List BlockId × Std.HashMap String Val × Std.HashMap String (BlockId × CTy) × Std.HashMap String CTy) :=
  match ks with
  | [] => none
  | .loop _ _ :: rest | .switchBreak :: rest => some (rest, [], locs, addr, tys)
  | .stmt _ :: rest => unwindBreakFast rest locs addr tys
  | .exitScope blks names pLoc pAddr pTys :: rest => do
    let (r, bs, l', a', t') ← unwindBreakFast rest (restoreFastLocals names pLoc locs) pAddr pTys
    return (r, blks ++ bs, l', a', t')

private def unwindContinueFast (ks : List FastCont) (locs : Std.HashMap String Val)
    (addr : Std.HashMap String (BlockId × CTy)) (tys : Std.HashMap String CTy) :
    Option (Expr × Stmt × List FastCont × List BlockId × Std.HashMap String Val × Std.HashMap String (BlockId × CTy) × Std.HashMap String CTy) :=
  match ks with
  | [] => none
  | .loop c b :: rest => some (c, b, rest, [], locs, addr, tys)
  | .stmt _ :: rest | .switchBreak :: rest => unwindContinueFast rest locs addr tys
  | .exitScope blks names pLoc pAddr pTys :: rest => do
    let (c, b, r, bs, l', a', t') ← unwindContinueFast rest (restoreFastLocals names pLoc locs) pAddr pTys
    return (c, b, r, blks ++ bs, l', a', t')

private def unwindAllScopesFast (ks : List FastCont) (locs : Std.HashMap String Val)
    (addr : Std.HashMap String (BlockId × CTy)) (tys : Std.HashMap String CTy) :
    List BlockId × Std.HashMap String Val × Std.HashMap String (BlockId × CTy) × Std.HashMap String CTy :=
  match ks with
  | [] => ([], locs, addr, tys)
  | .exitScope blks names pLoc pAddr pTys :: rest =>
    let (bs, l', a', t') := unwindAllScopesFast rest (restoreFastLocals names pLoc locs) pAddr pTys
    (blks ++ bs, l', a', t')
  | _ :: rest => unwindAllScopesFast rest locs addr tys

private def contToFast : List ContItem → List FastCont
  | [] => []
  | .stmt s :: r => .stmt s :: contToFast r
  | .loop c b :: r => .loop c b :: contToFast r
  | .switchBreak :: r => .switchBreak :: contToFast r
  | .exitScope _ _ _ _ _ :: r => contToFast r

/-! ## External Libc / POSIX Dispatcher for Real `curl` CLI -/

private def formatSnprintfFast (m : FastMem) (fmtBs : List UInt8) (vargs : List Val) : Except String (List UInt8) :=
  let rec go (cs : List UInt8) (vs : List Val) (acc : List UInt8) : Except String (List UInt8) :=
    match cs with
    | [] => .ok acc.reverse
    | 37 :: 37 :: rest => go rest vs (37 :: acc) -- %%
    | 37 :: rest =>
      -- Skip optional flags/width/precision/length modifiers; parse standard specifiers
      let isFlag (b : UInt8) := b == 45 || b == 43 || b == 32 || b == 35 || b == 48 -- - + ' ' # 0
      let isDigit (b : UInt8) := b >= 48 && b <= 57
      let flags := rest.takeWhile isFlag
      let zeroPad := flags.contains 48 && !flags.contains 45
      let r1 := rest.dropWhile isFlag
      let widthDigits := r1.takeWhile isDigit
      let width : Nat := widthDigits.foldl (fun n b => n * 10 + (b.toNat - 48)) 0
      let r2 := r1.dropWhile isDigit
      let r3 := match r2 with
        | 46 :: rem => rem.dropWhile isDigit -- .prec
        | _ => r2
      let (isLong, r4) := match r3 with
        | 108 :: 108 :: rem => (true, rem) -- ll
        | 108 :: rem => (true, rem) -- l
        | 122 :: rem => (true, rem) -- z
        | 106 :: rem => (true, rem) -- j
        | 116 :: rem => (true, rem) -- t
        | 104 :: 104 :: rem => (false, rem) -- hh
        | 104 :: rem => (false, rem) -- h
        | _ => (false, r3)
      let padBytes (bs : List UInt8) : List UInt8 :=
        if bs.length < width then
          let padCh : UInt8 := if zeroPad then 48 else 32
          List.replicate (width - bs.length) padCh ++ bs
        else bs
      match r4 with
      | 110 :: _ => .error "snprintf %n UB"
      | 115 :: rem => -- %s
        match vs with
        | .ptr b o s :: vs' =>
          match m.readCStr b o s with
          | some sbs => go rem vs' ((padBytes sbs).reverse ++ acc)
          | none => .error "snprintf %s invalid pointer UB"
        | _ => .error "snprintf %s missing/non-ptr arg UB"
      | 99 :: rem => -- %c
        match vs with
        | v :: vs' =>
          match Eval.valAsInt? v with
          | some (_, iv) => go rem vs' (UInt8.ofNat (iv.toNat % 256) :: acc)
          | none => .error "snprintf %c non-int arg UB"
        | [] => .error "snprintf %c missing arg UB"
      | 100 :: rem | 105 :: rem => -- %d / %i
        match vs with
        | v :: vs' =>
          match Eval.valAsInt? v with
          | some (_, iv) =>
            let s := toString iv
            go rem vs' ((padBytes s.toUTF8.toList).reverse ++ acc)
          | none => .error "snprintf %d non-int arg UB"
        | [] => .error "snprintf %d missing arg UB"
      | 117 :: rem => -- %u
        match vs with
        | v :: vs' =>
          match v with
          | .int _ bv =>
            let s := toString bv.toNat
            go rem vs' ((padBytes s.toUTF8.toList).reverse ++ acc)
          | _ => .error "snprintf %u non-int arg UB"
        | [] => .error "snprintf %u missing arg UB"
      | 111 :: rem => -- %o
        match vs with
        | v :: vs' =>
          match v with
          | .int _ bv =>
            let s := String.ofList (Nat.toDigits 8 bv.toNat)
            go rem vs' ((padBytes s.toUTF8.toList).reverse ++ acc)
          | _ => .error "snprintf %o non-int arg UB"
        | [] => .error "snprintf %o missing arg UB"
      | 120 :: rem | 88 :: rem => -- %x / %X
        let upper := r4.head? == some 88
        let _ := isLong
        match vs with
        | v :: vs' =>
          match v with
          | .int _ bv =>
            let digits := Nat.toDigits 16 bv.toNat
            let s := String.ofList (if upper then digits.map Char.toUpper else digits)
            go rem vs' ((padBytes s.toUTF8.toList).reverse ++ acc)
          | _ => .error "snprintf %x non-int arg UB"
        | [] => .error "snprintf %x missing arg UB"
      | 112 :: rem => -- %p
        match vs with
        | .null :: vs' =>
          go rem vs' ("(nil)".toUTF8.toList.reverse ++ acc)
        | .ptr b o _ :: vs' =>
          match m.blocks.get? b with
          | some blk =>
            let addr := ((blk.baseAddr.toNat : Int) + o.toInt).toNat
            let s := "0x" ++ String.ofList (Nat.toDigits 16 addr)
            go rem vs' (s.toUTF8.toList.reverse ++ acc)
          | none => .error "snprintf %p dead pointer"
        | _ => .error "snprintf %p non-ptr arg UB"
      | _ => .error "snprintf unmodeled format specifier"
    | c :: rest => go rest vs (c :: acc)
  go fmtBs vargs []

private def execCliExt (pol : SemPolicy) (ip : IndexedProg) (curVaArgs : List Val) (dstTy? : Option CTy)
    (fn : String) (args : List Val) (m : FastMem) (os : CliOS) :
    Except String (Val × FastMem × CliOS) :=
  match fn, args with
  -- va_list builtins
  | "__builtin_va_start", .ptr b 0 _ :: _ =>
    if (m.blocks.get? b).isSome then
      .ok (.void, m, { os with vaLists := os.vaLists.insert b curVaArgs })
    else .error "__builtin_va_start on dead block"
  | "__builtin_va_end", [.ptr b 0 _] =>
    .ok (.void, m, { os with vaLists := os.vaLists.erase b })
  | "__builtin_va_copy", [.ptr bd 0 _, .ptr bs 0 _] =>
    match os.vaLists.get? bs with
    | some vs => .ok (.void, m, { os with vaLists := os.vaLists.insert bd vs })
    | none => .error "__builtin_va_copy from uninit va_list"
  -- errno
  | "__errno_location", [] =>
    .ok (.ptr os.errnoBlk 0 ⟨0, 4, by decide⟩, m, os)
  -- Allocators
  | "malloc", [.int .u64 n] =>
    if n.toNat < ptrDiffLimit then
      let (bid, m') := m.alloc n.toNat 16 .rw .libcHeap (fun _ => .undef)
      .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
  | "calloc", [.int .u64 k, .int .u64 n] =>
    let tot := k.toNat * n.toNat
    if tot < ptrDiffLimit then
      let (bid, m') := m.alloc tot 16 .rw .libcHeap (fun _ => .byte 0)
      .ok (.ptr bid 0 ⟨0, tot, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
  | "free", [.null] => .ok (.void, m, os)
  | "free", [.ptr b off _] =>
    if off.toInt == 0 then
      match m.freeInDomain b .libcHeap with
      | some m' => .ok (.void, m', os)
      | none => .error "invalid/double/cross-domain free"
    else .error "free non-zero offset"
  | "realloc", [.null, .int .u64 n] =>
    if n.toNat < ptrDiffLimit then
      let (bid, m') := m.alloc n.toNat 16 .rw .libcHeap (fun _ => .undef)
      .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m', os)
    else .ok (.null, m, os)
  | "realloc", [.ptr b off _, .int .u64 n] =>
    if off.toInt != 0 then .error "realloc non-zero offset"
    else if n.toNat == 0 then .error "realloc(non-null, 0) C23 UB"
    else match m.blocks.get? b with
      | some blk =>
        if blk.domain != .libcHeap then .error "realloc non-heap pointer"
        else if n.toNat < ptrDiffLimit then
          match m.freeInDomain b .libcHeap with
          | none => .error "realloc free failed"
          | some m1 =>
            let (bid, m2) := m1.alloc n.toNat 16 .rw .libcHeap (fun i => if h : i < blk.size then blk.bytes[i]! else .undef)
            .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩, m2, os)
        else .ok (.null, m, os)
      | none => .error "realloc dangling pointer"
  | "strdup", [.ptr b off sub] =>
    match m.readCStr b off sub with
    | some bs =>
      let (bid, m') := m.allocCStr .rw .libcHeap bs
      .ok (.ptr bid 0 ⟨0, bs.length + 1, Nat.zero_le _⟩, m', os)
    | none => .error "strdup invalid C string"
  -- Memory operations
  | "memcpy", [dst, src, .int .u64 n] | "__builtin_memcpy", [dst, src, .int .u64 n] =>
    if n.toNat == 0 && pol.allowC2yZeroLen then
      if m.liveOrNull dst && m.liveOrNull src then .ok (dst, m, os)
      else .error "memcpy zero-len non-live pointer"
    else match dst, src with
      | .ptr bd od sd, .ptr bs os_ ss =>
        if !OS.disjointRanges bd od bs os_ n.toNat then .error "memcpy overlap"
        else match m.readBytes bs os_ ss n.toNat with
          | none => .error "memcpy src OOB"
          | some bytes =>
            match m.writeBytes bd od sd bytes with
            | some m' => .ok (dst, m', os)
            | none => .error "memcpy dst OOB or RO"
      | _, _ => .error "memcpy non-ptr"
  | "memmove", [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n]
  | "__builtin_memmove", [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n] =>
    match m.readBytes bs os_ ss n.toNat with
    | none => .error "memmove src OOB"
    | some bytes =>
      match m.writeBytes bd od sd bytes with
      | some m' => .ok (.ptr bd od sd, m', os)
      | none => .error "memmove dst OOB or RO"
  | "memset", [.ptr bd od sd, .int .i32 c, .int .u64 n]
  | "__builtin_memset", [.ptr bd od sd, .int .i32 c, .int .u64 n] =>
    let bs := List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256)))
    match m.writeBytes bd od sd bs with
    | some m' => .ok (.ptr bd od sd, m', os)
    | none => .error "memset OOB or RO"
  | "explicit_bzero", [.ptr bd od sd, .int .u64 n] =>
    let bs := List.replicate n.toNat (.byte 0)
    match m.writeBytes bd od sd bs with
    | some m' => .ok (.void, m', os)
    | none => .error "explicit_bzero OOB or RO"
  | "memcmp", [p1, p2, .int .u64 n] | "bcmp", [p1, p2, .int .u64 n] =>
    if n.toNat == 0 && pol.allowC2yZeroLen then
      if m.liveOrNull p1 && m.liveOrNull p2 then .ok (.int .i32 0, m, os)
      else .error "memcmp zero-len dangling ptr UB"
    else match p1, p2 with
      | .ptr b1 o1 s1, .ptr b2 o2 s2 =>
        match m.readBytes b1 o1 s1 n.toNat, m.readBytes b2 o2 s2 n.toNat with
        | some r1, some r2 =>
          match memBytesConcreteFast m r1, memBytesConcreteFast m r2 with
          | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
          | _, _ => .error "memcmp uninitialized byte UB"
        | _, _ => .error "memcmp OOB UB"
      | _, _ => .error "memcmp invalid pointer UB"
  | "memchr", [.ptr b off sub, .int .i32 c, .int .u64 n] =>
    match m.readBytes b off sub n.toNat >>= OS.allConcreteBytes with
    | some bs =>
      let target := UInt8.ofNat (c.toNat % 256)
      match bs.findIdx? (· == target) with
      | some idx => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub, m, os)
      | none => .ok (.null, m, os)
    | none => .error "memchr OOB or undef"
  | "memrchr", [.ptr b off sub, .int .i32 c, .int .u64 n] =>
    match m.readBytes b off sub n.toNat >>= OS.allConcreteBytes with
    | some bs =>
      let target := UInt8.ofNat (c.toNat % 256)
      match bs.reverse.findIdx? (· == target) with
      | some ridx =>
        let idx := bs.length - 1 - ridx
        .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub, m, os)
      | none => .ok (.null, m, os)
    | none => .error "memrchr OOB or undef"
  -- String operations
  | "strlen", [.ptr b off sub] =>
    match m.strlenAt b off sub with
    | some len => .ok (.int .u64 (BitVec.ofNat 64 len), m, os)
    | none => .error "strlen OOB or missing NUL"
  | "strcmp", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
    | _, _ => .error "strcmp OOB or missing NUL"
  | "strcasecmp", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (cmpBytesCase bs1 bs2).toInt), m, os)
    | _, _ => .error "strcasecmp OOB or missing NUL"
  | "strncmp", [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 n] =>
    let scan (b : BlockId) (o : Int64) (s : SubObj) (lim : Nat) : Option (List UInt8) :=
      let rec go (i : Nat) (acc : List UInt8) : Option (List UInt8) :=
        if i ≥ lim then some acc.reverse
        else match m.readBytes b (Int64.ofInt (o.toInt + i)) s 1 with
          | some [.byte 0] => some ((0 : UInt8) :: acc).reverse
          | some [.byte c] => go (i + 1) (c :: acc)
          | _ => none
      termination_by lim - i
      go 0 []
    match scan b1 o1 s1 n.toNat, scan b2 o2 s2 n.toNat with
    | some bs1, some bs2 => .ok (.int .i32 (BitVec.ofInt 32 (OS.cmpBytes bs1 bs2).toInt), m, os)
    | _, _ => .error "strncmp OOB or undef"
  | "strchr", [.ptr b off sub, .int .i32 c] =>
    match m.strlenAt b off sub with
    | some len =>
      match (m.readBytes b off sub (len + 1)).bind OS.allConcreteBytes with
      | some bs =>
        let target := UInt8.ofNat (c.toNat % 256)
        match bs.findIdx? (· == target) with
        | some idx => .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub, m, os)
        | none => .ok (.null, m, os)
      | none => .error "strchr uninit"
    | none => .error "strchr OOB or missing NUL"
  | "strrchr", [.ptr b off sub, .int .i32 c] =>
    match m.strlenAt b off sub with
    | some len =>
      match (m.readBytes b off sub (len + 1)).bind OS.allConcreteBytes with
      | some bs =>
        let target := UInt8.ofNat (c.toNat % 256)
        match bs.reverse.findIdx? (· == target) with
        | some ridx =>
          let idx := bs.length - 1 - ridx
          .ok (.ptr b (Int64.ofInt (off.toInt + idx)) sub, m, os)
        | none => .ok (.null, m, os)
      | none => .error "strrchr uninit"
    | none => .error "strrchr OOB or missing NUL"
  | "strcspn", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 =>
      let idx := (bs1.findIdx? (fun c => bs2.contains c)).getD bs1.length
      .ok (.int .u64 (BitVec.ofNat 64 idx), m, os)
    | _, _ => .error "strcspn OOB or missing NUL"
  | "strspn", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 =>
      let idx := (bs1.findIdx? (fun c => !bs2.contains c)).getD bs1.length
      .ok (.int .u64 (BitVec.ofNat 64 idx), m, os)
    | _, _ => .error "strspn OOB or missing NUL"
  | "strpbrk", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 =>
      match bs1.findIdx? (fun c => bs2.contains c) with
      | some idx => .ok (.ptr b1 (Int64.ofInt (o1.toInt + idx)) s1, m, os)
      | none => .ok (.null, m, os)
    | _, _ => .error "strpbrk OOB or missing NUL"
  | "strstr", [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match m.readCStr b1 o1 s1, m.readCStr b2 o2 s2 with
    | some bs1, some bs2 =>
      match findSublist? bs1 bs2 with
      | some idx => .ok (.ptr b1 (Int64.ofInt (o1.toInt + idx)) s1, m, os)
      | none => .ok (.null, m, os)
    | _, _ => .error "strstr OOB or missing NUL"
  -- stdio FILE* streams
  | "fopen", [.ptr bp op sp, .ptr bm om sm] | "fopen64", [.ptr bp op sp, .ptr bm om sm] =>
    match m.readCStrString bp op sp, m.readCStrString bm om sm with
    | some path, some mode =>
      let isTruncWrite := mode.contains 'w'
      let isAppend := mode.contains 'a'
      let isPlus := mode.contains '+'
      if isTruncWrite || isAppend then
        if canCreateFile os path then
          let fd := os.nextFd
          let (sblk, m') := m.alloc 16 8 .rw .libcHeap (fun _ => .byte 0)
          let initData :=
            if isAppend then (os.writtenFiles.get? path).orElse (fun () => os.roFiles.get? path) |>.getD ByteArray.empty
            else ByteArray.empty
          let st : CliStream := { fd, path? := some path, data := initData, pos := initData.size, writable := true }
          let os' := { os with
            nextFd := fd + 1
            openFds := fd :: os.openFds
            streams := os.streams.insert sblk st
            fdToStream := os.fdToStream.insert fd sblk
            writtenFiles := os.writtenFiles.insert path initData }
          .ok (.ptr sblk 0 ⟨0, 16, by decide⟩, m', os')
        else
          .ok (.null, setErrno m os 2, os) -- ENOENT
      else
        match (os.writtenFiles.get? path).orElse (fun () => os.roFiles.get? path) with
        | some data =>
          let fd := os.nextFd
          let (sblk, m') := m.alloc 16 8 .rw .libcHeap (fun _ => .byte 0)
          let st : CliStream := { fd, path? := some path, data, pos := 0, writable := isPlus }
          let os' := { os with
            nextFd := fd + 1
            openFds := fd :: os.openFds
            streams := os.streams.insert sblk st
            fdToStream := os.fdToStream.insert fd sblk }
          .ok (.ptr sblk 0 ⟨0, 16, by decide⟩, m', os')
        | none => .ok (.null, setErrno m os 2, os) -- ENOENT
    | _, _ => .error "fopen invalid path or mode"
  | "freopen", [.ptr bp op sp, .ptr bm om sm, .ptr sb 0 _]
  | "freopen64", [.ptr bp op sp, .ptr bm om sm, .ptr sb 0 _] =>
    match m.readCStrString bp op sp, m.readCStrString bm om sm, os.streams.get? sb with
    | some path, some mode, some oldSt =>
      let isWrite := mode.contains 'w' || mode.contains 'a'
      if isWrite then
        if canCreateFile os path then
          let st' : CliStream := { fd := oldSt.fd, path? := some path, writable := true, stdKind := none }
          let os' := { os with
            streams := os.streams.insert sb st'
            writtenFiles := os.writtenFiles.insert path ByteArray.empty }
          .ok (.ptr sb 0 ⟨0, 16, by decide⟩, m, os')
        else .ok (.null, setErrno m os 2, os)
      else match os.roFiles.get? path with
        | some data =>
          let st' : CliStream := { fd := oldSt.fd, path? := some path, data, pos := 0, writable := false, stdKind := none }
          .ok (.ptr sb 0 ⟨0, 16, by decide⟩, m, { os with streams := os.streams.insert sb st' })
        | none => .ok (.null, setErrno m os 2, os)
    | _, _, _ => .error "freopen invalid args"
  | "fclose", [.ptr sb 0 _] =>
    match os.streams.get? sb with
    | some st =>
      let m' := match m.freeInDomain sb .libcHeap with | some m2 => m2 | none => m
      let os' := { os with
        openFds := os.openFds.erase st.fd
        streams := os.streams.erase sb
        fdToStream := os.fdToStream.erase st.fd }
      .ok (.int .i32 0, m', os')
    | none => .error "fclose invalid FILE*"
  | "fflush", [.null] => .ok (.int .i32 0, m, os)
  | "fflush", [.ptr sb 0 _] =>
    if (os.streams.get? sb).isSome then .ok (.int .i32 0, m, os)
    else .error "fflush invalid FILE*"
  | "fileno", [.ptr sb 0 _] =>
    match os.streams.get? sb with
    | some st => .ok (.int .i32 (BitVec.ofInt 32 st.fd.toInt), m, os)
    | none => .error "fileno invalid FILE*"
  | "feof", [.ptr sb 0 _] =>
    match os.streams.get? sb with
    | some st => .ok (.int .i32 (if st.eof then 1 else 0), m, os)
    | none => .error "feof invalid FILE*"
  | "ferror", [.ptr sb 0 _] =>
    match os.streams.get? sb with
    | some st => .ok (.int .i32 (if st.err then 1 else 0), m, os)
    | none => .error "ferror invalid FILE*"
  | "fputc", [.int .i32 c, .ptr sb 0 _] | "putc", [.int .i32 c, .ptr sb 0 _] =>
    let b := UInt8.ofNat (c.toNat % 256)
    match writeStreamBytes os sb (ByteArray.mk #[b]) with
    | some os' => .ok (.int .i32 (BitVec.ofNat 32 b.toNat), m, os')
    | none => .ok (.int .i32 (BitVec.ofInt 32 (-1)), m, os)
  | "putchar", [.int .i32 c] =>
    let b := UInt8.ofNat (c.toNat % 256)
    .ok (.int .i32 (BitVec.ofNat 32 b.toNat), m, { os with stdoutBuf := os.stdoutBuf.push b })
  | "fputs", [.ptr bp op sp, .ptr sb 0 _] =>
    match m.readCStr bp op sp with
    | some bs =>
      match writeStreamBytes os sb (ByteArray.mk bs.toArray) with
      | some os' => .ok (.int .i32 0, m, os')
      | none => .ok (.int .i32 (BitVec.ofInt 32 (-1)), m, os)
    | none => .error "fputs invalid string"
  | "puts", [.ptr bp op sp] =>
    match m.readCStr bp op sp with
    | some bs =>
      let out := ByteArray.mk (bs.toArray.push 10)
      .ok (.int .i32 0, m, { os with stdoutBuf := os.stdoutBuf ++ out })
    | none => .error "puts invalid string"
  | "fwrite", [.ptr bp op sp, .int .u64 sz, .int .u64 nmemb, .ptr sb 0 _] =>
    let tot := sz.toNat * nmemb.toNat
    if tot == 0 then .ok (.int .u64 0, m, os)
    else match m.readBytes bp op sp tot >>= OS.allConcreteBytes with
      | some bs =>
        match writeStreamBytes os sb (ByteArray.mk bs.toArray) with
        | some os' => .ok (.int .u64 nmemb, m, os')
        | none => .ok (.int .u64 0, m, os)
      | none => .error "fwrite src OOB or undef"
  | "fread", [.ptr bd od sd, .int .u64 sz, .int .u64 nmemb, .ptr sb 0 _] =>
    match os.streams.get? sb with
    | none => .error "fread invalid FILE*"
    | some st =>
      let tot := sz.toNat * nmemb.toNat
      if tot == 0 || sz.toNat == 0 then .ok (.int .u64 0, m, os)
      else
        let avail := st.data.size - st.pos
        let nread := min tot avail
        let items := nread / sz.toNat
        let bytesRead := items * sz.toNat
        let chunk := (List.range bytesRead).map fun i => MemByte.byte (st.data.get! (st.pos + i))
        match m.writeBytes bd od sd chunk with
        | none => .error "fread dst OOB or RO"
        | some m' =>
          let st' := { st with pos := st.pos + bytesRead, eof := st.pos + bytesRead >= st.data.size }
          .ok (.int .u64 (BitVec.ofNat 64 items), m', { os with streams := os.streams.insert sb st' })
  | "fgets", [.ptr bd od sd, .int .i32 maxN, .ptr sb 0 _] =>
    match os.streams.get? sb with
    | none => .error "fgets invalid FILE*"
    | some st =>
      if maxN.toInt ≤ 0 then .ok (.null, m, os)
      else if st.pos ≥ st.data.size then
        let st' := { st with eof := true }
        .ok (.null, m, { os with streams := os.streams.insert sb st' })
      else
        let maxChars := (maxN.toInt - 1).toNat
        let rec scan (p : Nat) (acc : List MemByte) (rem : Nat) : Nat × List MemByte × Bool :=
          match rem with
          | 0 => (p, acc.reverse, false)
          | r + 1 =>
            if p ≥ st.data.size then (p, acc.reverse, true)
            else
              let c := st.data.get! p
              if c == 10 then (p + 1, (.byte c :: acc).reverse, false)
              else scan (p + 1) (.byte c :: acc) r
        let (p', chars, hitEof) := scan st.pos [] maxChars
        let toWrite := chars ++ [.byte 0]
        match m.writeBytes bd od sd toWrite with
        | none => .error "fgets dst OOB or RO"
        | some m' =>
          let st' := { st with pos := p', eof := st.eof || hitEof }
          .ok (.ptr bd od sd, m', { os with streams := os.streams.insert sb st' })
  | "getc", [.ptr sb 0 _] | "fgetc", [.ptr sb 0 _] =>
    match os.streams.get? sb with
    | none => .error "getc invalid FILE*"
    | some st =>
      if st.pos ≥ st.data.size then
        .ok (.int .i32 (BitVec.ofInt 32 (-1)), m, { os with streams := os.streams.insert sb { st with eof := true } })
      else
        let c := st.data.get! st.pos
        .ok (.int .i32 (BitVec.ofNat 32 c.toNat), m, { os with streams := os.streams.insert sb { st with pos := st.pos + 1 } })
  -- POSIX fd & fs
  | "fcntl", .int .i32 fd :: .int .i32 cmd :: _ | "fcntl64", .int .i32 fd :: .int .i32 cmd :: _ =>
    if cmd == 1 then
      let fd32 : Int32 := Int32.ofInt fd.toInt
      if fd32 ∈ os.openFds then .ok (.int .i32 0, m, os)
      else .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 9, os) -- EBADF
    else .ok (.int .i32 0, m, os)
  | "open", .ptr b off sub :: .int .i32 flags :: rest
  | "open64", .ptr b off sub :: .int .i32 flags :: rest =>
    match m.readCStrString b off sub with
    | none => .error "open path not a valid C string"
    | some path =>
      let modeOk := !OS.openNeedsMode flags || match rest with
        | .int .i32 _ :: _ | .int .u32 _ :: _ => true
        | _ => false
      if !modeOk then .error "open with O_CREAT missing mode"
      else if path == "/dev/null" then
        let fd := os.nextFd
        .ok (.int .i32 (BitVec.ofInt 32 fd.toInt), m, { os with nextFd := fd + 1, openFds := fd :: os.openFds })
      else match os.roFiles.get? path with
        | some data =>
          let fd := os.nextFd
          let (sblk, m') := m.alloc 16 8 .rw .libcHeap (fun _ => .byte 0)
          let st : CliStream := { fd, path? := some path, data, pos := 0, writable := false }
          .ok (.int .i32 (BitVec.ofInt 32 fd.toInt), m',
            { os with nextFd := fd + 1, openFds := fd :: os.openFds,
                      streams := os.streams.insert sblk st, fdToStream := os.fdToStream.insert fd sblk })
        | none => .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 2, os) -- ENOENT
  | "close", [.int .i32 fd] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∈ os.openFds then
      .ok (.int .i32 0, m, { os with openFds := os.openFds.erase fd32, sockFds := os.sockFds.erase fd32 })
    else .error "double/invalid close(fd)"
  | "read", [.int .i32 fd, .ptr b off sub, .int .u64 cnt] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∉ os.openFds then .error "read on closed/invalid fd"
    else match m.blocks.get? b with
      | some blk =>
        if blk.perm != .rw || !FastMem.inSubBounds blk sub off cnt.toNat then .error "read OOB or RO"
        else match os.fdToStream.get? fd32 with
          | some sb =>
            match os.streams.get? sb with
            | some st =>
              let avail := st.data.size - st.pos
              let nread := min cnt.toNat avail
              let chunk := (List.range nread).map fun i => MemByte.byte (st.data.get! (st.pos + i))
              match m.writeBytes b off sub chunk with
              | some m' =>
                let st' := { st with pos := st.pos + nread, eof := st.pos + nread >= st.data.size }
                .ok (.int .i64 (BitVec.ofNat 64 nread), m', { os with streams := os.streams.insert sb st' })
              | none => .error "read dst write UB"
            | none => .error "read missing stream backing fd"
          | none => .ok (.int .i64 0, m, os) -- /dev/null fd
      | none => .error "read dead block"
  | "isatty", [.int .i32 _] => .ok (.int .i32 0, m, os)
  | "ioctl", _ => .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 25, os) -- ENOTTY
  | "tcgetattr", _ | "tcsetattr", _ => .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 25, os)
  | "stat", [.ptr bp op sp, .ptr bst ost sst]
  | "stat64", [.ptr bp op sp, .ptr bst ost sst] =>
    match m.readCStrString bp op sp with
    | none => .error "stat invalid path"
    | some path =>
      match os.roFiles.get? path with
      | some data =>
        -- Write minimal valid stat struct (st_mode = S_IFREG | 0644 at off 24, st_size at off 48 on x86_64 Linux)
        let sz := match ip.tagMap.get? "stat" with | some r => r.size | none => 144
        let zeros := List.replicate sz (.byte 0)
        match m.writeBytes bst ost sst zeros with
        | none => .error "stat buf OOB"
        | some m1 =>
          let m2 := (m1.writeTyped ip.prog.tags bst (Int64.ofInt (ost.toInt + 24)) sst (.int .u32) (.int .u32 (BitVec.ofNat 32 0o100644))).getD m1
          let m3 := (m2.writeTyped ip.prog.tags bst (Int64.ofInt (ost.toInt + 48)) sst (.int .i64) (.int .i64 (BitVec.ofNat 64 data.size))).getD m2
          .ok (.int .i32 0, m3, os)
      | none => .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 2, os) -- ENOENT
  | "fstat", [.int .i32 fd, .ptr bst ost sst]
  | "fstat64", [.int .i32 fd, .ptr bst ost sst] =>
    let fd32 : Int32 := Int32.ofInt fd.toInt
    if fd32 ∉ os.openFds then .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 9, os)
    else
      let sz := match ip.tagMap.get? "stat" with | some r => r.size | none => 144
      match m.writeBytes bst ost sst (List.replicate sz (.byte 0)) with
      | none => .error "fstat buf OOB"
      | some m1 =>
        let fileSz := match os.fdToStream.get? fd32 >>= os.streams.get? with
          | some st => st.data.size
          | none => 0
        let mode : Nat := if fd32 == 0 || fd32 == 1 || fd32 == 2 then 0o010600 else 0o100644
        let m2 := (m1.writeTyped ip.prog.tags bst (Int64.ofInt (ost.toInt + 24)) sst (.int .u32) (.int .u32 (BitVec.ofNat 32 mode))).getD m1
        let m3 := (m2.writeTyped ip.prog.tags bst (Int64.ofInt (ost.toInt + 48)) sst (.int .i64) (.int .i64 (BitVec.ofNat 64 fileSz))).getD m2
        .ok (.int .i32 0, m3, os)
  -- Environment, locale, signals, time, pthreads, misc
  | "getenv", [.ptr bp op sp] =>
    match m.readCStrString bp op sp with
    | none => .error "getenv invalid name"
    | some k =>
      match os.envVars.get? k with
      | none => .ok (.null, m, os)
      | some val =>
        match os.envCache.get? k with
        | some bid =>
          match m.blocks.get? bid with
          | some blk => .ok (.ptr bid 0 (FastMem.fullSubObj blk), m, os)
          | none => .ok (.null, m, os)
        | none =>
          let (bid, m') := m.allocString .ro .global val
          let blk := m'.blocks.get! bid
          .ok (.ptr bid 0 (FastMem.fullSubObj blk), m', { os with envCache := os.envCache.insert k bid })
  | "setlocale", [_, _] =>
    let (bid, m') := m.allocString .ro .global "C"
    .ok (.ptr bid 0 ⟨0, 2, by decide⟩, m', os)
  | "geteuid", [] => .ok (.int .u32 1000, m, os)
  | "getpwuid", [_] => .ok (.null, m, os)
  | "signal", [.int .i32 _, _] => .ok (.null, m, os)
  | "sigaction", [_, _, oldact] =>
    match oldact with
    | .ptr b off sub =>
      let sz := match ip.tagMap.get? "sigaction" with | some r => r.size | none => 152
      match m.writeBytes b off sub (List.replicate sz (.byte 0)) with
      | some m' => .ok (.int .i32 0, m', os)
      | none => .error "sigaction oldact OOB"
    | _ => .ok (.int .i32 0, m, os)
  | "alarm", [_] => .ok (.int .u32 0, m, os)
  | "time", [.null] => .ok (.int .i64 1700000000, m, os)
  | "time", [.ptr b off sub] =>
    match m.writeTyped ip.prog.tags b off sub (.int .i64) (.int .i64 1700000000) with
    | some m' => .ok (.int .i64 1700000000, m', os)
    | none => .error "time ptr write UB"
  | "clock_gettime", [_, .ptr b off sub] =>
    match m.writeBytes b off sub (List.replicate 16 (.byte 0)) with
    | some m' =>
      let m'' := (m'.writeTyped ip.prog.tags b off sub (.int .i64) (.int .i64 1000)).getD m'
      .ok (.int .i32 0, m'', os)
    | none => .error "clock_gettime OOB"
  | "gettimeofday", [.ptr b off sub, _] =>
    match m.writeBytes b off sub (List.replicate 16 (.byte 0)) with
    | some m' =>
      let m'' := (m'.writeTyped ip.prog.tags b off sub (.int .i64) (.int .i64 1700000000)).getD m'
      .ok (.int .i32 0, m'', os)
    | none => .error "gettimeofday OOB"
  | "arc4random", [] => .ok (.int .u32 0x12345678, m, os)
  | "pthread_mutex_init", [_, _] | "pthread_mutex_destroy", [_]
  | "pthread_mutex_lock", [_] | "pthread_mutex_unlock", [_] => .ok (.int .i32 0, m, os)
  | "htons", [.int .u16 x] | "ntohs", [.int .u16 x] =>
    let n := x.toNat
    let sw := ((n &&& 0xFF) <<< 8) ||| ((n >>> 8) &&& 0xFF)
    .ok (.int .u16 (BitVec.ofNat 16 sw), m, os)
  | "htonl", [.int .u32 x] | "ntohl", [.int .u32 x] =>
    let n := x.toNat
    let sw := ((n &&& 0xFF) <<< 24) ||| (((n >>> 8) &&& 0xFF) <<< 16) |||
              (((n >>> 16) &&& 0xFF) <<< 8) ||| ((n >>> 24) &&& 0xFF)
    .ok (.int .u32 (BitVec.ofNat 32 sw), m, os)
  | "strerror_r", [.int .i32 errnum, .ptr bd od sd, .int .u64 buflen]
  | "__xpg_strerror_r", [.int .i32 errnum, .ptr bd od sd, .int .u64 buflen] =>
    let msgStr := match errnum.toInt with
      | 2 => "No such file or directory"
      | 13 => "Permission denied"
      | 22 => "Invalid argument"
      | 111 => "Connection refused"
      | _ => "error"
    let msg := msgStr.toUTF8.toList
    if buflen.toNat > 0 then
      let take := min msg.length (buflen.toNat - 1)
      let bs := (msg.take take).map MemByte.byte ++ [.byte 0]
      match m.writeBytes bd od sd bs with
      | some m' =>
        if fn == "__xpg_strerror_r" then .ok (.int .i32 0, m', os)
        else .ok (.ptr bd od sd, m', os)
      | none => .error "strerror_r OOB"
    else
      if fn == "__xpg_strerror_r" then .ok (.int .i32 0, m, os)
      else .ok (.ptr bd od sd, m, os)
  | "__sigsetjmp", [_, _] | "_setjmp", [_] | "setjmp", [_] =>
    .ok (.int .i32 0, m, os)
  -- Offline network stubs (deterministic matching `127.0.0.1:<port>` + non-existing hosts)
  | "socket", [.int .i32 _, .int .i32 _, .int .i32 _] =>
    let fd := os.nextFd
    .ok (.int .i32 (BitVec.ofInt 32 fd.toInt), m,
      { os with nextFd := fd + 1, openFds := fd :: os.openFds, sockFds := os.sockFds.insert fd true })
  | "setsockopt", _ | "getsockopt", _ => .ok (.int .i32 0, m, os)
  | "getsockname", _ | "getpeername", _ =>
    .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 107, os) -- ENOTCONN
  | "poll", _ | "select", _ => .ok (.int .i32 0, m, os)
  | "connect", [.int .i32 _, _, _] =>
    .ok (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os 111, os) -- ECONNREFUSED
  | "getaddrinfo", [nodeVal, svcVal, _, .ptr bres ores sres] =>
    let host? : Option String := match nodeVal with
      | .ptr bn on sn => m.readCStrString bn on sn
      | _ => none
    let portNat : Nat := match svcVal with
      | .ptr bs os_ ss =>
        match (m.readCStrString bs os_ ss).bind String.toNat? with
        | some p => p
        | none => 80
      | _ => 80
    match host? with
    | some "127.0.0.1" | some "localhost" =>
      -- Allocate struct addrinfo (48 bytes on x86_64) + sockaddr_in (16 bytes)
      let (saBlk, m1) := m.alloc 16 4 .rw .libcHeap (fun _ => .byte 0)
      -- AF_INET = 2, port = big endian, ip = 127.0.0.1
      let saBytes : List MemByte :=
        [.byte 2, .byte 0, .byte (UInt8.ofNat ((portNat >>> 8) &&& 0xFF)), .byte (UInt8.ofNat (portNat &&& 0xFF)),
         .byte 127, .byte 0, .byte 0, .byte 1] ++ List.replicate 8 (.byte 0)
      let m2 := (m1.writeBytes saBlk 0 ⟨0, 16, by decide⟩ saBytes).getD m1
      let (aiBlk, m3) := m2.alloc 48 8 .rw .libcHeap (fun _ => .byte 0)
      -- ai_family @4 = AF_INET(2), ai_socktype @8 = SOCK_STREAM(1), ai_protocol @12 = 6, ai_addrlen @16 = 16, ai_addr @24 = saBlk
      let m4 := (m3.writeTyped ip.prog.tags aiBlk 4 ⟨0, 48, by decide⟩ (.int .i32) (.int .i32 2)).getD m3
      let m5 := (m4.writeTyped ip.prog.tags aiBlk 8 ⟨0, 48, by decide⟩ (.int .i32) (.int .i32 1)).getD m4
      let m6 := (m5.writeTyped ip.prog.tags aiBlk 12 ⟨0, 48, by decide⟩ (.int .i32) (.int .i32 6)).getD m5
      let m7 := (m6.writeTyped ip.prog.tags aiBlk 16 ⟨0, 48, by decide⟩ (.int .u32) (.int .u32 16)).getD m6
      let m8 := (m7.writeTyped ip.prog.tags aiBlk 24 ⟨0, 48, by decide⟩ (.ptr .void) (.ptr saBlk 0 ⟨0, 16, by decide⟩)).getD m7
      match m8.writeTyped ip.prog.tags bres ores sres (.ptr .void) (.ptr aiBlk 0 ⟨0, 48, by decide⟩) with
      | some m9 => .ok (.int .i32 0, m9, os)
      | none => .error "getaddrinfo res write UB"
    | _ =>
      let m1 := (m.writeTyped ip.prog.tags bres ores sres (.ptr .void) .null).getD m
      .ok (.int .i32 (BitVec.ofInt 32 (-2)), m1, os) -- EAI_NONAME
  | "freeaddrinfo", [.null] => .ok (.void, m, os)
  | "freeaddrinfo", [.ptr b 0 _] =>
    let m1 := match m.readTyped ip.prog.tags b 24 ⟨0, 48, by decide⟩ (.ptr .void) with
      | some (.ptr sb 0 _) => (m.freeInDomain sb .libcHeap).getD m
      | _ => m
    let m2 := (m1.freeInDomain b .libcHeap).getD m1
    .ok (.void, m2, os)
  | "getifaddrs", [.ptr bres ores sres] =>
    let m1 := (m.writeTyped ip.prog.tags bres ores sres (.ptr .void) .null).getD m
    .ok (.int .i32 0, m1, os)
  | "freeifaddrs", [_] => .ok (.void, m, os)
  | "if_nametoindex", [_] => .ok (.int .u32 0, m, os)
  -- printf / fprintf / sprintf / snprintf / string & math helpers / builtins
  | "printf", .ptr bf of_ sf :: vargs =>
    match m.readCStr bf of_ sf with
    | none => .error "printf bad format"
    | some fmtBs =>
      if OS.hasPctN fmtBs then .error "printf %n UB"
      else match formatSnprintfFast m fmtBs vargs with
        | .error msg => .error msg
        | .ok rendered =>
          .ok (.int .i32 (BitVec.ofNat 32 rendered.length), m,
               { os with stdoutBuf := os.stdoutBuf ++ ByteArray.mk rendered.toArray })
  | "fprintf", .ptr sb 0 _ :: .ptr bf of_ sf :: vargs =>
    match m.readCStr bf of_ sf with
    | none => .error "fprintf bad format"
    | some fmtBs =>
      if OS.hasPctN fmtBs then .error "fprintf %n UB"
      else match formatSnprintfFast m fmtBs vargs with
        | .error msg => .error msg
        | .ok rendered =>
          match writeStreamBytes os sb (ByteArray.mk rendered.toArray) with
          | some os' => .ok (.int .i32 (BitVec.ofNat 32 rendered.length), m, os')
          | none => .error "fprintf invalid FILE*"
  | "sprintf", .ptr bd od sd :: .ptr bf of_ sf :: vargs =>
    match m.readCStr bf of_ sf with
    | none => .error "sprintf bad format"
    | some fmtBs =>
      if OS.hasPctN fmtBs then .error "sprintf %n UB"
      else match formatSnprintfFast m fmtBs vargs with
        | .error msg => .error msg
        | .ok rendered =>
          let outBs := rendered.map MemByte.byte ++ [.byte 0]
          match m.writeBytes bd od sd outBs with
          | some m' => .ok (.int .i32 (BitVec.ofNat 32 rendered.length), m', os)
          | none => .error "sprintf write UB"
  | "strcpy", [.ptr bd od sd, .ptr bs os_ ss] =>
    match m.readCStr bs os_ ss with
    | none => .error "strcpy src OOB or missing NUL"
    | some sbs =>
      match m.writeBytes bd od sd (sbs.map MemByte.byte ++ [.byte 0]) with
      | some m' => .ok (.ptr bd od sd, m', os)
      | none => .error "strcpy dst OOB or RO"
  | "strncpy", [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n] =>
    let rec readUpTo (i : Nat) (acc : List MemByte) : Option (List MemByte) :=
      if i >= n.toNat then some acc.reverse
      else match m.readBytes bs (Int64.ofInt (os_.toInt + i)) ss 1 with
        | some [.byte 0] => some (acc.reverse ++ List.replicate (n.toNat - i) (.byte 0))
        | some [.byte c] => readUpTo (i + 1) (.byte c :: acc)
        | _ => none
    match readUpTo 0 [] with
    | none => .error "strncpy src OOB or undef"
    | some outBs =>
      match m.writeBytes bd od sd outBs with
      | some m' => .ok (.ptr bd od sd, m', os)
      | none => .error "strncpy dst OOB or RO"
  | "strcat", [.ptr bd od sd, .ptr bs os_ ss] =>
    match m.strlenAt bd od sd, m.readCStr bs os_ ss with
    | some dlen, some sbs =>
      match m.writeBytes bd (Int64.ofInt (od.toInt + dlen)) sd (sbs.map MemByte.byte ++ [.byte 0]) with
      | some m' => .ok (.ptr bd od sd, m', os)
      | none => .error "strcat dst OOB or RO"
    | _, _ => .error "strcat invalid string"
  | "abs", [.int .i32 x] =>
    if x.toInt == -2147483648 then .error "abs(INT_MIN) UB"
    else .ok (.int .i32 (BitVec.ofInt 32 (Int.natAbs x.toInt)), m, os)
  | "labs", [.int .i64 x] | "llabs", [.int .i64 x] =>
    if x.toInt == -9223372036854775808 then .error s!"{fn}(LLONG_MIN) UB"
    else .ok (.int .i64 (BitVec.ofInt 64 (Int.natAbs x.toInt)), m, os)
  | "snprintf", dst :: .int .u64 maxSz :: .ptr bf of_ sf :: vargs =>
    match m.readCStr bf of_ sf with
    | none => .error "snprintf bad format"
    | some fmtBs =>
      if OS.hasPctN fmtBs then .error "snprintf %n UB"
      else match formatSnprintfFast m fmtBs vargs with
        | .error msg => .error msg
        | .ok rendered =>
          if maxSz.toNat == 0 then
            if m.liveOrNull dst then .ok (.int .i32 (BitVec.ofNat 32 rendered.length), m, os)
            else .error "snprintf size=0 dangling dst"
          else match dst with
            | .ptr bd od sd =>
              let outLen := min rendered.length (maxSz.toNat - 1)
              let outBs := (rendered.take outLen).map MemByte.byte ++ [.byte 0]
              match m.writeBytes bd od sd outBs with
              | some m' => .ok (.int .i32 (BitVec.ofNat 32 rendered.length), m', os)
              | none => .error "snprintf write UB"
            | _ => .error "snprintf NULL dst"
  | "__builtin_ctz", [.int .u32 x] =>
    if x.toNat == 0 then .error "__builtin_ctz(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 32).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_ctzl", [.int .u64 x] | "__builtin_ctzll", [.int .u64 x] =>
    if x.toNat == 0 then .error s!"{fn}(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 64).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_clz", [.int .u32 x] =>
    if x.toNat == 0 then .error "__builtin_clz(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 32).find? (fun i => ((x.toNat >>> (31 - i)) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_clzl", [.int .u64 x] | "__builtin_clzll", [.int .u64 x] =>
    if x.toNat == 0 then .error s!"{fn}(0) UB"
    else .ok (.int .i32 (BitVec.ofNat 32 (((List.range 64).find? (fun i => ((x.toNat >>> (63 - i)) &&& 1) == 1)).getD 0)), m, os)
  | "__builtin_popcountl", [.int .u64 x] =>
    let c := ((List.range 64).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length
    .ok (.int .i32 (BitVec.ofNat 32 c), m, os)
  | "__builtin_bswap64", [.int .u64 x] =>
    let swapped := (List.range 8).foldl (fun acc i => acc ||| (((x.toNat >>> (8 * i)) &&& 0xFF) <<< (8 * (7 - i)))) 0
    .ok (.int .u64 (BitVec.ofNat 64 swapped), m, os)
  | "__builtin_expect", [.int .i64 e, .int .i64 _] => .ok (.int .i64 e, m, os)
  | "__builtin_add_overflow", [.int k1 a, .int k2 b, .ptr blk off sub]
  | "__builtin_sub_overflow", [.int k1 a, .int k2 b, .ptr blk off sub]
  | "__builtin_mul_overflow", [.int k1 a, .int k2 b, .ptr blk off sub] =>
    if h : k1 = k2 then
      let b' : BitVec k1.bits := h ▸ b
      let r : Int := OS.arithOvfRes fn k1 a b'
      match m.writeTyped [] blk off sub (.int k1) (.int k1 (BitVec.ofInt k1.bits r)) with
      | some m' => .ok (.bool (!k1.inRange r), m', os)
      | none => .error s!"{fn} write UB"
    else .error s!"{fn} kind mismatch"
  | "__builtin_prefetch", _ => .ok (.void, m, os)
  | "__builtin_constant_p", [_] => .ok (.int .i32 0, m, os)
  | "__c11_atomic_init", [.ptr b off sub, v] =>
    let ty : CTy := match v with | .int k _ => .int k | .bool _ => .bool | _ => .int .u32
    match m.writeTyped [] b off sub ty v with
    | some m' => .ok (.void, m', os)
    | none => .error "__c11_atomic_init UB"
  | "__c11_atomic_store", [.ptr b off sub, v, .int .i32 _] =>
    let ty : CTy := match v with | .int k _ => .int k | .bool _ => .bool | _ => .int .u32
    match m.writeTyped [] b off sub ty v with
    | some m' => .ok (.void, m', os)
    | none => .error "__c11_atomic_store UB"
  | "__c11_atomic_load", [.ptr b off sub, .int .i32 _] =>
    let ty : CTy := match dstTy? with
      | some t => t.unqual
      | none => match m.blocks.get? b with
        | some blk => if blk.size == 1 then .bool else if blk.size == 8 then .int .u64 else .int .u32
        | none => .int .u32
    match m.readTyped [] b off sub ty with
    | some v => .ok (v, m, os)
    | none => .error "__c11_atomic_load UB"
  | "__c11_atomic_exchange", [.ptr b off sub, v, .int .i32 _] =>
    let ty : CTy := match v with | .int k _ => .int k | .bool _ => .bool | _ => .int .i32
    match m.readTyped [] b off sub ty with
    | some old =>
      match m.writeTyped [] b off sub ty v with
      | some m' => .ok (old, m', os)
      | none => .error "__c11_atomic_exchange write UB"
    | none => .error "__c11_atomic_exchange read UB"
  | "__c11_atomic_fetch_add", [.ptr b off sub, .int k dv, .int .i32 _] =>
    match m.readTyped [] b off sub (.int k) with
    | some (.int k' old) =>
      if h : k' = k then
        let old' : BitVec k.bits := h ▸ old
        match m.writeTyped [] b off sub (.int k) (.int k (old' + dv)) with
        | some m' => .ok (.int k old', m', os)
        | none => .error "__c11_atomic_fetch_add write UB"
      else .error "__c11_atomic_fetch_add kind mismatch"
    | _ => .error "__c11_atomic_fetch_add read UB"
  | "__c11_atomic_fetch_sub", [.ptr b off sub, .int k dv, .int .i32 _] =>
    match m.readTyped [] b off sub (.int k) with
    | some (.int k' old) =>
      if h : k' = k then
        let old' : BitVec k.bits := h ▸ old
        match m.writeTyped [] b off sub (.int k) (.int k (old' - dv)) with
        | some m' => .ok (.int k old', m', os)
        | none => .error "__c11_atomic_fetch_sub write UB"
      else .error "__c11_atomic_fetch_sub kind mismatch"
    | _ => .error "__c11_atomic_fetch_sub read UB"
  | _, _ => .error s!"unmodeled or invalid external call `{fn}` (nargs={args.length})"

/-! ## Global Initialization & Main Execution Loop -/

private def spliceBytesFast (arr : Array MemByte) (off : Nat) (bs : List MemByte) : Array MemByte :=
  let rec go (a : Array MemByte) (i : Nat) : List MemByte → Array MemByte
    | [] => a
    | b :: rest =>
      let a' := if off + i < a.size then a.set! (off + i) b else a
      go a' (i + 1) rest
  go arr 0 bs

private def spliceBitsFast (arr : Array MemByte) (off bitStart width valNat : Nat) : Array MemByte :=
  let byteSpan := (bitStart + width + 7) / 8
  let curBytes := (List.range byteSpan).map fun i =>
    match arr[off + i]! with | .byte c => c | _ => 0
  let curNat := bytesToNatLE curBytes
  let mask := ((1 <<< width) - 1) <<< bitStart
  let newNat := (curNat &&& (((1 <<< (byteSpan * 8)) - 1) ^^^ mask)) ||| ((valNat &&& ((1 <<< width) - 1)) <<< bitStart)
  spliceBytesFast arr off ((natToBytesLE byteSpan newNat).map MemByte.byte)

mutual
private def evalGlobalInitFast (ip : IndexedProg) (m : FastMem) (ty : CTy) : GlobalInit → Option (List MemByte)
  | .zero | .nil => some (List.replicate (ip.sizeofTy ty.unqual) (.byte 0))
  | .expr (.strLit bs) =>
    match ty.unqual with
    | .array e n =>
      if e.unqual == .int .i8 || e.unqual == .int .u8 then some ((List.range n).map fun i => .byte (bs.getD i 0))
      else none
    | _ => do
      let v ← evalExprFast {} ip {} {} m (.strLit bs)
      Mem.encodeVal ty (← evalCastFast m ty v)
  | .expr e => do
    let v ← evalExprFast {} ip {} {} m e
    Mem.encodeVal ty (← evalCastFast m ty v)
  | .unionField fname gi => do
    let .unionTy tag := ty.unqual | none
    let rec_ ← ip.tagMap.get? tag
    let fl ← rec_.fields.find? (·.name == fname)
    let bs ← evalGlobalInitFast ip m fl.ty gi
    return (spliceBytesFast (Array.replicate rec_.size (.byte 0)) 0 bs).toList
  | .cons h t => match ty.unqual with
    | .array elemTy n => evalArrayInitFast ip m elemTy n (.cons h t)
    | .structTy tag => do
      let rec_ ← ip.tagMap.get? tag
      let arr ← evalStructInitFast ip m rec_.fields (.cons h t) (Array.replicate rec_.size (.byte 0))
      return arr.toList
    | .unionTy tag => do
      let rec_ ← ip.tagMap.get? tag
      match rec_.fields with
      | fl :: _ =>
        let bs ← evalGlobalInitFast ip m fl.ty h
        return (spliceBytesFast (Array.replicate rec_.size (.byte 0)) 0 bs).toList
      | [] => some (List.replicate rec_.size (.byte 0))
    | _ => evalGlobalInitFast ip m ty h

private def evalArrayInitFast (ip : IndexedProg) (m : FastMem) (elemTy : CTy) : Nat → GlobalInit → Option (List MemByte)
  | 0, _ => some []
  | n + 1, .nil | n + 1, .zero => some (List.replicate ((n + 1) * ip.sizeofTy elemTy.unqual) (.byte 0))
  | n + 1, .cons g gs => do
    let hd ← evalGlobalInitFast ip m elemTy g
    let tl ← evalArrayInitFast ip m elemTy n gs
    return hd ++ tl
  | _, _ => none

private def evalStructInitFast (ip : IndexedProg) (m : FastMem) : List FieldLayout → GlobalInit → Array MemByte → Option (Array MemByte)
  | [], _, acc | _, .nil, acc | _, .zero, acc => some acc
  | _ :: fs, .cons .zero gs, acc => evalStructInitFast ip m fs gs acc
  | fl :: fs, .cons g gs, acc =>
    match fl.bitOffset? with
    | some (bs, bw) => do
      let rv : Nat ← match g with
        | .expr e => do
          match (← evalCastFast m fl.ty (← evalExprFast {} ip {} {} m e)) with
          | .bool x => some (if x then 1 else 0) | .int _ bv => some bv.toNat | _ => none
        | _ => none
      evalStructInitFast ip m fs gs (spliceBitsFast acc fl.offset bs bw rv)
    | none => do
      let bs ← evalGlobalInitFast ip m fl.ty g
      evalStructInitFast ip m fs gs (spliceBytesFast acc fl.offset bs)
  | _, _, _ => none
end

structure CliExecResult where
  exitCode? : Option Int := none
  ubMsg? : Option String := none
  outOfFuel : Bool := false
  steps : Nat := 0
  stdout : ByteArray := ByteArray.empty
  stderr : ByteArray := ByteArray.empty
  writtenFiles : List (String × ByteArray) := []

private inductive FastRunState where
  | running (stmt : Stmt) (frames : List FastFrame) (m : FastMem) (os : CliOS)
  | returned (v : Val) (m : FastMem) (os : CliOS)

private def eraseVaLists (va : Std.HashMap BlockId (List Val)) (blks : List BlockId) : Std.HashMap BlockId (List Val) :=
  blks.foldl (fun acc b => acc.erase b) va

private def stepFast (ip : IndexedProg) (pol : SemPolicy) : FastRunState → Except String FastRunState
  | .returned v m os => .ok (.returned v m os)
  | .running _ [] _ _ => .error "empty frame stack"
  | .running stmt (fr :: rest) m os =>
    match stmt with
    | .skip =>
      match fr.rest with
      | .stmt sNext :: items => .ok (.running sNext ({ fr with rest := items } :: rest) m os)
      | .loop c b :: items => .ok (.running (.whileLoop c b) ({ fr with rest := items } :: rest) m os)
      | .switchBreak :: items => .ok (.running .skip ({ fr with rest := items } :: rest) m os)
      | .exitScope blks names pLoc pAddr pTys :: items =>
        .ok (.running .skip
          ({ fr with
             locals := restoreFastLocals names pLoc fr.locals
             addrLocals := pAddr
             localTys := pTys
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          (m.freeStack blks) { os with vaLists := eraseVaLists os.vaLists blks })
      | [] =>
        let m' := (m.freeStack fr.stackBlks).popFrame
        let os' := { os with vaLists := eraseVaLists os.vaLists fr.stackBlks }
        if fr.retTy.isVoid then
          match rest with
          | [] => .ok (.returned .void m' os')
          | caller :: rs =>
            if fr.retDst?.isSome then .error "void function fell off end with non-none retDst"
            else .ok (.running .skip (caller :: rs) m' os')
        else if rest.isEmpty && fr.fnSym == ⟨none, "main"⟩ && fr.retTy == .int .i32 then
          .ok (.returned (.int .i32 0) m' os')
        else match rest with
          -- C11 §6.9.1p12: reaching `}` of a non-void function is UB only if the caller uses the return value.
          | caller :: rs =>
            if fr.retDst?.isNone then .ok (.running .skip (caller :: rs) m' os')
            else .error s!"fell off end of non-void function `{fr.fnSym.name}`"
          | [] => .error s!"fell off end of non-void function `{fr.fnSym.name}`"
    | .seq s1 s2 =>
      .ok (.running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) m os)
    | .scope decls body =>
      match allocFastLocals ip m decls fr.addrLocals [] with
      | none => .error "scope stack local allocation failed"
      | some (addr', newBlks, m') =>
        let locs' := decls.foldl (fun acc d => acc.erase d.name) fr.locals
        let tys' := decls.foldl (fun acc d => acc.insert d.name d.ty) fr.localTys
        .ok (.running body
          ({ fr with
             locals := locs'
             localTys := tys'
             addrLocals := addr'
             stackBlks := newBlks ++ fr.stackBlks
             rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys :: fr.rest } :: rest)
          m' os)
    | .setLocal name (.vaArg apExpr ty) =>
      match evalExprFast pol ip fr.locals fr.addrLocals m apExpr with
      | some (.ptr b 0 _) =>
        match os.vaLists.get? b with
        | some (v :: rem) =>
          match coerceArgFast m ty v with
          | some v' =>
            match setFastLocal m fr.localTys fr.locals name v' with
            | some loc' =>
              .ok (.running .skip ({ fr with locals := loc' } :: rest) m { os with vaLists := os.vaLists.insert b rem })
            | none => .error s!"va_arg setLocal UB in `{name}`"
          | none => .error s!"va_arg type mismatch UB in `{name}`"
        | some [] => .error s!"va_arg past end of varargs UB in `{name}`"
        | none => .error s!"va_arg on uninit/ended va_list UB in `{name}`"
      | _ => .error s!"va_arg bad pointer UB in `{name}`"
    | .setLocal name rhs =>
      match evalExprFast pol ip fr.locals fr.addrLocals m rhs with
      | none => .error s!"evalExpr UB in setLocal `{name}` (fn={fr.fnSym.name})"
      | some v =>
        match setFastLocal m fr.localTys fr.locals name v with
        | none => .error s!"setLocalTyped UB in `{name}` (fn={fr.fnSym.name})"
        | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) m os)
    | .load dst addr ty =>
      match evalExprFast pol ip fr.locals fr.addrLocals m addr with
      | some (.ptr b off sub) =>
        match ty.unqual with
        | .structTy _ | .unionTy _ =>
          let sz := ip.sizeofTy ty.unqual
          let al := max 1 (ip.alignofTy ty.unqual)
          match m.readBytes b off sub sz with
          | none => .error s!"struct load UB in `{dst}` (fn={fr.fnSym.name})"
          | some raw =>
            let (tb, m') := m.allocBytes al .rw .stack raw.toArray
            let sv := Val.ptr tb 0 ⟨0, sz, Nat.zero_le _⟩
            match setFastLocal m' fr.localTys fr.locals dst sv with
            | none => .error s!"struct load assign UB in `{dst}` (fn={fr.fnSym.name})"
            | some loc' => .ok (.running .skip ({ fr with locals := loc', stackBlks := tb :: fr.stackBlks } :: rest) m' os)
        | _ =>
          match m.readTyped ip.prog.tags b off sub ty with
          | none => .error s!"load UB in `{dst}` (fn={fr.fnSym.name})"
          | some v =>
            match setFastLocal m fr.localTys fr.locals dst v with
            | none => .error s!"load cast UB in `{dst}` (fn={fr.fnSym.name})"
            | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) m os)
      | _ => .error s!"load non-pointer in `{dst}` (fn={fr.fnSym.name})"
    | .store addr ty val =>
      match evalExprFast pol ip fr.locals fr.addrLocals m addr,
            evalExprFast pol ip fr.locals fr.addrLocals m val with
      | some (.ptr b off sub), some v =>
        match ty.unqual, v with
        | .structTy _, .ptr sb so ssub | .unionTy _, .ptr sb so ssub =>
          let sz := ip.sizeofTy ty.unqual
          match m.readBytes sb so ssub sz with
          | none => .error s!"struct store read UB (fn={fr.fnSym.name})"
          | some raw =>
            match m.writeBytes b off sub raw with
            | none => .error s!"struct store write UB (fn={fr.fnSym.name})"
            | some m' => .ok (.running .skip (fr :: rest) m' os)
        | _, _ =>
          match evalCastFast m ty v with
          | none => .error s!"store cast UB (fn={fr.fnSym.name})"
          | some v' =>
            match m.writeTyped ip.prog.tags b off sub ty v' with
            | none => .error s!"store memory UB (fn={fr.fnSym.name})"
            | some m' => .ok (.running .skip (fr :: rest) m' os)
      | _, _ => .error s!"store non-pointer or bad value (fn={fr.fnSym.name})"
    | .loadBitfield dst base tag fld =>
      match evalExprFast pol ip fr.locals fr.addrLocals m base, ip.fieldLayout? tag fld with
      | some (.ptr b off sub), some fl =>
        match m.readBitfield b off sub fl with
        | none => .error s!"loadBitfield UB in `{dst}` ({tag}.{fld})"
        | some v =>
          match setFastLocal m fr.localTys fr.locals dst v with
          | none => .error s!"loadBitfield cast UB in `{dst}`"
          | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) m os)
      | _, _ => .error s!"loadBitfield bad base or missing field `{tag}.{fld}`"
    | .storeBitfield base tag fld val =>
      match evalExprFast pol ip fr.locals fr.addrLocals m base,
            ip.fieldLayout? tag fld,
            evalExprFast pol ip fr.locals fr.addrLocals m val with
      | some (.ptr b off sub), some fl, some v =>
        match evalCastFast m fl.ty v with
        | none => .error s!"storeBitfield cast UB ({tag}.{fld})"
        | some v' =>
          match m.writeBitfield b off sub fl v' with
          | none => .error s!"storeBitfield memory UB ({tag}.{fld})"
          | some m' => .ok (.running .skip (fr :: rest) m' os)
      | _, _, _ => .error s!"storeBitfield bad base/field/val `{tag}.{fld}`"
    | .switchStmt cond cases =>
      match (evalExprFast pol ip fr.locals fr.addrLocals m cond).bind Eval.valAsInt? with
      | some (_, iv) =>
        .ok (.running (Eval.selectSwitchCase iv cases) ({ fr with rest := .switchBreak :: fr.rest } :: rest) m os)
      | none => .error s!"switch condition UB (fn={fr.fnSym.name})"
    | .switchCase _ _ _ => .error "bare switchCase outside switch"
    | .ifElse cond t e =>
      match (evalExprFast pol ip fr.locals fr.addrLocals m cond).bind Eval.isTruthy with
      | some true => .ok (.running t (fr :: rest) m os)
      | some false => .ok (.running e (fr :: rest) m os)
      | none => .error s!"if condition UB (fn={fr.fnSym.name})"
    | .whileLoop cond b =>
      match (evalExprFast pol ip fr.locals fr.addrLocals m cond).bind Eval.isTruthy with
      | some true => .ok (.running b ({ fr with rest := .loop cond b :: fr.rest } :: rest) m os)
      | some false => .ok (.running .skip (fr :: rest) m os)
      | none => .error s!"while condition UB (fn={fr.fnSym.name})"
    | .breakStmt =>
      match unwindBreakFast fr.rest fr.locals fr.addrLocals fr.localTys with
      | some (items, blks, loc', addr', tys') =>
        .ok (.running .skip
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          (m.freeStack blks) { os with vaLists := eraseVaLists os.vaLists blks })
      | none => .error "break outside loop"
    | .continueStmt =>
      match unwindContinueFast fr.rest fr.locals fr.addrLocals fr.localTys with
      | some (c, b, items, blks, loc', addr', tys') =>
        .ok (.running (.whileLoop c b)
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := items } :: rest)
          (m.freeStack blks) { os with vaLists := eraseVaLists os.vaLists blks })
      | none => .error "continue outside loop"
    | .labelStmt _ b => .ok (.running b (fr :: rest) m os)
    | .gotoStmt lbl =>
      match (ip.fnMap.get? fr.fnSym).bind (fun fn => Eval.findLabel lbl fn.body []) with
      | some (target, k') =>
        let (blks, loc', addr', tys') := unwindAllScopesFast fr.rest fr.locals fr.addrLocals fr.localTys
        .ok (.running target
          ({ fr with
             locals := loc'
             addrLocals := addr'
             localTys := tys'
             stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b))
             rest := contToFast k' } :: rest)
          (m.freeStack blks) { os with vaLists := eraseVaLists os.vaLists blks })
      | none => .error s!"goto unknown label `{lbl}`"
    | .call dst? callee argExprs =>
      match evalExprFast pol ip fr.locals fr.addrLocals m callee,
            argExprs.mapM (evalExprFast pol ip fr.locals fr.addrLocals m) with
      | some (.fnPtr sym sig), some argVals =>
        match ip.fnMap.get? sym with
        | some fn =>
          let calleeSig : CTy := .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic
          if !fnSigCompat sig calleeSig then
            .error s!"indirect call incompatible fnPtr signature calling `{sym.name}`"
          else match coerceArgsFast m (fn.params.map (·.2)) fn.variadic argVals, m.pushFrame with
          | some coerced, some m1 =>
            match allocFastLocals ip m1 fn.locals {} [] with
            | none => .error s!"stack local allocation failed in `{sym.name}`"
            | some (addrLocs0, sBlks0, m2) =>
              match bindFastParams ip m2 fn.params (coerced.take fn.params.length) {} addrLocs0 sBlks0 with
              | none => .error s!"struct param bind failed in `{sym.name}`"
              | some (locs, addrLocs, sBlks, m3) =>
                let ltys := fn.params.foldl (fun acc (n, t) => acc.insert n t)
                  (fn.locals.foldl (fun acc d => acc.insert d.name d.ty) {})
                let newFr : FastFrame := {
                  fnSym := fn.sym
                  retTy := fn.retTy
                  localTys := ltys
                  locals := locs
                  addrLocals := addrLocs
                  stackBlks := sBlks
                  vaArgs := coerced.drop fn.params.length
                  retDst? := dst?
                  rest := []
                }
                .ok (.running fn.body (newFr :: fr :: rest) m3 os)
          | _, none => .error s!"stack overflow calling `{sym.name}`"
          | none, _ => .error s!"bad arg coercion calling `{sym.name}`"
        | none =>
          let isGenericBuiltin := sym.name.startsWith "__builtin_" || sym.name.startsWith "__c11_atomic_"
          let protoOk : Bool :=
            if isGenericBuiltin then true
            else match ip.extProtoMap.get? sym.name with
              | some ep => fnSigCompat sig (.fnPtr ep.retTy ep.params ep.variadic)
              | none => true
          if !protoOk then
            .error s!"indirect call incompatible ext fnPtr signature calling `{sym.name}`"
          else match sig.unqual with
          | .fnPtr _ ptys va =>
            match coerceArgsFast m ptys va argVals with
            | none => .error s!"ext call arg coercion failed `{sym.name}`"
            | some coerced =>
              if (sym.name == "exit" || sym.name == "_exit" || sym.name == "_Exit") then
                match coerced with
                | [.int .i32 code] => .ok (.returned (.int .i32 code) m os)
                | _ => .error s!"invalid exit args (caller={fr.fnSym.name})"
              else if sym.name == "abort" || sym.name == "__assert_fail" then
                .error s!"program aborted via `{sym.name}` (caller={fr.fnSym.name})"
              else
              let dstTy? := dst?.bind fr.localTys.get?
              match execCliExt pol ip fr.vaArgs dstTy? sym.name coerced m os with
              | .error msg => .error s!"{msg} (caller={fr.fnSym.name})"
              | .ok (rv, m', os') =>
                match dst? with
                | none => .ok (.running .skip (fr :: rest) m' os')
                | some d =>
                  match setFastLocal m' fr.localTys fr.locals d rv with
                  | some loc' => .ok (.running .skip ({ fr with locals := loc' } :: rest) m' os')
                  | none => .error s!"ext return cast UB `{d}`"
          | _ => .error "call non-fnPtr sig"
      | _, _ => .error s!"call bad callee or args (caller={fr.fnSym.name})"
    | .returnStmt val? =>
      let rv? : Option Val := match val? with
        | none => if fr.retTy.isVoid then some .void else none
        | some e => (evalExprFast pol ip fr.locals fr.addrLocals m e).bind (evalCastFast m fr.retTy)
      match rv? with
      | none => .error s!"return value UB (fn={fr.fnSym.name})"
      | some rv =>
        let structRetBytes? : Option (Option (List MemByte × Nat)) :=
          match fr.retTy.unqual, rv with
          | .structTy _, .ptr sb so ssub | .unionTy _, .ptr sb so ssub =>
            let sz := ip.sizeofTy fr.retTy.unqual
            let al := max 1 (ip.alignofTy fr.retTy.unqual)
            (m.readBytes sb so ssub sz).map (fun raw => some (raw, al))
          | .structTy _, _ | .unionTy _, _ => none
          | _, _ => some none
        match structRetBytes? with
        | none => .error s!"struct return copy UB (fn={fr.fnSym.name})"
        | some sret? =>
          let m' := (m.freeStack fr.stackBlks).popFrame
          let os' := { os with vaLists := eraseVaLists os.vaLists fr.stackBlks }
          match rest with
          | [] => .ok (.returned rv m' os')
          | caller :: rs =>
            match fr.retDst? with
            | none => .ok (.running .skip (caller :: rs) m' os')
            | some d =>
              match sret? with
              | some (raw, al) =>
                let (tb, m2) := m'.allocBytes al .rw .stack raw.toArray
                let sv := Val.ptr tb 0 ⟨0, raw.length, Nat.zero_le _⟩
                match setFastLocal m2 caller.localTys caller.locals d sv with
                | some loc' => .ok (.running .skip ({ caller with locals := loc', stackBlks := tb :: caller.stackBlks } :: rs) m2 os')
                | none => .error s!"struct return assign UB `{d}`"
              | none =>
                match setFastLocal m' caller.localTys caller.locals d rv with
                | some loc' => .ok (.running .skip ({ caller with locals := loc' } :: rs) m' os')
                | none => .error s!"return assign cast UB `{d}`"

/-- Pure Core-IR `bsearch` calling the C comparator via native `Stmt.call`. -/
private def syntheticBsearchFn : FnDef :=
  let cvoidPtr : CTy := .ptr (.const_ .void)
  let cmpTy : CTy := .fnPtr (.int .i32) [cvoidPtr, cvoidPtr] false
  let charPtr : CTy := .ptr (.int .i8)
  { sym := ⟨none, "bsearch"⟩
    retTy := .ptr .void
    params := [("key", cvoidPtr), ("base", cvoidPtr), ("nmemb", .int .u64), ("size", .int .u64), ("compar", cmpTy)]
    variadic := false
    locals := [
      { name := "lo", ty := .int .u64 },
      { name := "hi", ty := .int .u64 },
      { name := "mid", ty := .int .u64 },
      { name := "elem", ty := charPtr },
      { name := "c", ty := .int .i32 }
    ]
    body :=
      .seq (.setLocal "lo" (.intLit .u64 0))
      (.seq (.setLocal "hi" (.var "nmemb" (.int .u64)))
      (.seq
        (.whileLoop (.binary .lt (.var "lo" (.int .u64)) (.var "hi" (.int .u64)) (.int .i32))
          (.seq (.setLocal "mid" (.binary .add (.var "lo" (.int .u64))
                    (.binary .div (.binary .sub (.var "hi" (.int .u64)) (.var "lo" (.int .u64)) (.int .u64))
                      (.intLit .u64 2) (.int .u64)) (.int .u64)))
          (.seq (.setLocal "elem" (.ptrAdd (.cast charPtr (.var "base" cvoidPtr)) (.int .i8)
                    (.binary .mul (.var "mid" (.int .u64)) (.var "size" (.int .u64)) (.int .u64))))
          (.seq (.call (some "c") (.var "compar" cmpTy) [.var "key" cvoidPtr, .cast cvoidPtr (.var "elem" charPtr)])
            (.ifElse (.binary .eq (.var "c" (.int .i32)) (.intLit .i32 0) (.int .i32))
              (.returnStmt (some (.cast (.ptr .void) (.var "elem" charPtr))))
              (.ifElse (.binary .lt (.var "c" (.int .i32)) (.intLit .i32 0) (.int .i32))
                (.setLocal "hi" (.var "mid" (.int .u64)))
                (.setLocal "lo" (.binary .add (.var "mid" (.int .u64)) (.intLit .u64 1) (.int .u64)))))))))
        (.returnStmt (some (.nullPtr .void))))) }

/-- Pure Core-IR `qsort` (insertion sort using `malloc` scratch + `memcpy` + native C comparator call). -/
private def syntheticQsortFn : FnDef :=
  let voidPtr : CTy := .ptr .void
  let cvoidPtr : CTy := .ptr (.const_ .void)
  let cmpTy : CTy := .fnPtr (.int .i32) [cvoidPtr, cvoidPtr] false
  let charPtr : CTy := .ptr (.int .i8)
  let mallocFn : Expr := .addrOfFn ⟨none, "malloc"⟩ voidPtr [.int .u64] false
  let freeFn : Expr := .addrOfFn ⟨none, "free"⟩ .void [voidPtr] false
  let memcpyFn : Expr := .addrOfFn ⟨none, "memcpy"⟩ voidPtr [voidPtr, cvoidPtr, .int .u64] false
  { sym := ⟨none, "qsort"⟩
    retTy := .void
    params := [("base", voidPtr), ("nmemb", .int .u64), ("size", .int .u64), ("compar", cmpTy)]
    variadic := false
    locals := [
      { name := "tmp", ty := voidPtr },
      { name := "i", ty := .int .u64 },
      { name := "j", ty := .int .u64 },
      { name := "p1", ty := charPtr },
      { name := "p2", ty := charPtr },
      { name := "c", ty := .int .i32 }
    ]
    body :=
      .ifElse (.binary .le (.var "nmemb" (.int .u64)) (.intLit .u64 1) (.int .i32))
        (.returnStmt none)
        (.seq (.call (some "tmp") mallocFn [.var "size" (.int .u64)])
        (.seq (.ifElse (.binary .eq (.var "tmp" voidPtr) (.nullPtr .void) (.int .i32)) (.returnStmt none) .skip)
        (.seq (.setLocal "i" (.intLit .u64 1))
        (.seq
          (.whileLoop (.binary .lt (.var "i" (.int .u64)) (.var "nmemb" (.int .u64)) (.int .i32))
            (.seq (.setLocal "j" (.var "i" (.int .u64)))
            (.seq
              (.whileLoop (.binary .gt (.var "j" (.int .u64)) (.intLit .u64 0) (.int .i32))
                (.seq (.setLocal "p1" (.ptrAdd (.cast charPtr (.var "base" voidPtr)) (.int .i8)
                          (.binary .mul (.binary .sub (.var "j" (.int .u64)) (.intLit .u64 1) (.int .u64)) (.var "size" (.int .u64)) (.int .u64))))
                (.seq (.setLocal "p2" (.ptrAdd (.cast charPtr (.var "base" voidPtr)) (.int .i8)
                          (.binary .mul (.var "j" (.int .u64)) (.var "size" (.int .u64)) (.int .u64))))
                (.seq (.call (some "c") (.var "compar" cmpTy) [.cast cvoidPtr (.var "p1" charPtr), .cast cvoidPtr (.var "p2" charPtr)])
                  (.ifElse (.binary .gt (.var "c" (.int .i32)) (.intLit .i32 0) (.int .i32))
                    (.seq (.call none memcpyFn [.var "tmp" voidPtr, .cast cvoidPtr (.var "p1" charPtr), .var "size" (.int .u64)])
                    (.seq (.call none memcpyFn [.cast voidPtr (.var "p1" charPtr), .cast cvoidPtr (.var "p2" charPtr), .var "size" (.int .u64)])
                    (.seq (.call none memcpyFn [.cast voidPtr (.var "p2" charPtr), .cast cvoidPtr (.var "tmp" voidPtr), .var "size" (.int .u64)])
                      (.setLocal "j" (.binary .sub (.var "j" (.int .u64)) (.intLit .u64 1) (.int .u64))))))
                    .breakStmt)))))
              (.setLocal "i" (.binary .add (.var "i" (.int .u64)) (.intLit .u64 1) (.int .u64))))))
          (.seq (.call none freeFn [.var "tmp" voidPtr]) (.returnStmt none)))))) }

/-- Link a list of `TranslationUnit`s into a deduplicated `Program` and pre-build `HashMap` indexes. -/
def prepareProgram (tus : List TranslationUnit) : Program × Std.HashMap String RecordLayout × Std.HashMap SymRef FnDef := Id.run do
  let mut tagMap : Std.HashMap String RecordLayout := {}
  let mut tags : List RecordLayout := []
  let mut globSeen : Std.HashMap SymRef Bool := {}
  let mut globals : List GlobalDef := []
  let mut fnMap : Std.HashMap SymRef FnDef := {}
  let mut fns : List FnDef := []
  let mut extSeen : Std.HashMap SymRef Bool := {}
  let mut extProtos : List FnProto := []
  for tu in tus do
    for tg in tu.tags do
      if !tagMap.contains tg.tag then
        tagMap := tagMap.insert tg.tag tg
        tags := tg :: tags
    for g in tu.globals do
      if !globSeen.contains g.sym then
        globSeen := globSeen.insert g.sym true
        globals := g :: globals
    for f in tu.fns do
      if !fnMap.contains f.sym then
        fnMap := fnMap.insert f.sym f
        fns := f :: fns
    for p in tu.extProtos do
      if !extSeen.contains p.sym then
        extSeen := extSeen.insert p.sym true
        extProtos := p :: extProtos
  for sf in [syntheticBsearchFn, syntheticQsortFn] do
    if !fnMap.contains sf.sym then
      fnMap := fnMap.insert sf.sym sf
      fns := sf :: fns
  let prog : Program := { tags := tags.reverse, globals := globals.reverse, fns := fns.reverse, extProtos := extProtos.reverse }
  return (prog, tagMap, fnMap)

/-- Pre-initialized program snapshot (string pool + all globals evaluated ONCE, reusable across all CLI tests!). -/
structure PreparedCliProg where
  ip : IndexedProg
  baseMem : FastMem
  errnoBlk : BlockId
  stdinBlk : BlockId
  stdoutBlk : BlockId
  stderrBlk : BlockId

def initCliProgram (tus : List TranslationUnit) : Except String PreparedCliProg := do
  let (prog, tagMap, fnMap) := prepareProgram tus
  let mut m : FastMem := {}
  let (ebid, m1) := m.alloc 4 4 .rw .global (fun _ => .byte 0)
  m := m1
  -- Allocate _IO_FILE structs for stdin / stdout / stderr
  let (inBlk, m2) := m.alloc 16 8 .rw .global (fun _ => .byte 0)
  let (outBlk, m3) := m2.alloc 16 8 .rw .global (fun _ => .byte 0)
  let (errBlk, m4) := m3.alloc 16 8 .rw .global (fun _ => .byte 0)
  m := m4
  -- Populate string pool
  let strs := Core.collectProgStrs prog
  for bs in strs do
    if !m.strPool.contains bs then
      let (bid, m') := m.allocCStr .ro .global bs
      m := { m' with strPool := m'.strPool.insert bs bid }
  -- Allocate all globals (zero-initialized, rw initially so global inits can populate .ro tables)
  let allG := Core.allInitGlobals prog
  let mut gMap : Std.HashMap SymRef (BlockId × CTy) := {}
  let extProtoMap : Std.HashMap String FnProto :=
    prog.extProtos.foldl (fun acc ep => acc.insert ep.sym.name ep) {}
  let ip0 : IndexedProg := { prog, tagMap, fnMap, extProtoMap, globalMap := {} }
  for g in allG do
    if !gMap.contains g.sym then
      let sz := max 1 (ip0.sizeofTy g.ty)
      let al := max 1 (ip0.alignofTy g.ty)
      let initFn : Nat → MemByte := match g.initBytes? with
        | some bs => fun i => .byte (bs.getD i 0)
        | none => fun _ => .byte 0
      let (bid, m') := m.alloc sz al .rw .global initFn
      m := m'
      gMap := gMap.insert g.sym (bid, g.ty)
  -- Wire stdin / stdout / stderr global pointers to their _IO_FILE blocks!
  let wireStd (symName : String) (fblk : BlockId) (mem : FastMem) : FastMem :=
    match gMap.get? ⟨none, symName⟩ with
    | some (gblk, gty) =>
      (mem.writeTyped prog.tags gblk 0 ⟨0, 8, by decide⟩ gty (.ptr fblk 0 ⟨0, 16, by decide⟩)).getD mem
    | none => mem
  m := wireStd "stdin" inBlk m
  m := wireStd "stdout" outBlk m
  m := wireStd "stderr" errBlk m
  let ip : IndexedProg := { prog, tagMap, fnMap, extProtoMap, globalMap := gMap }
  -- Evaluate global initializers & freeze const globals to .ro
  for g in allG do
    match g.init?, gMap.get? g.sym with
    | some gi, some (bid, _) =>
      match evalGlobalInitFast ip m g.ty gi with
      | none => throw s!"global initializer UB for `{g.sym.name}`"
      | some bs =>
        match m.blocks.get? bid with
        | none => throw s!"missing global block `{g.sym.name}`"
        | some blk =>
          let arr := spliceBytesFast blk.bytes 0 bs
          let perm := if g.isConst then Perm.ro else Perm.rw
          m := { m with blocks := m.blocks.insert bid { blk with bytes := arr, perm } }
    | none, some (bid, _) =>
      if g.isConst then
        if let some blk := m.blocks.get? bid then
          m := { m with blocks := m.blocks.insert bid { blk with perm := .ro } }
    | _, _ => pure ()
  return { ip, baseMem := m, errnoBlk := ebid, stdinBlk := inBlk, stdoutBlk := outBlk, stderrBlk := errBlk }

/-- Execute `main(argc, argv)` on a prepared program with the given CLI arguments, env, and files. -/
def runCli (prep : PreparedCliProg) (cfg : CliConfig) (fuel : Nat := 2000000)
    (pol : SemPolicy := {}) : CliExecResult :=
  match prep.ip.fnMap.get? ⟨none, "main"⟩ with
  | none => { ubMsg? := some "entry function `main` not found" }
  | some mainFn =>
    if mainFn.retTy.unqual != .int .i32 then
      { ubMsg? := some "C11 §5.1.2.2.1 UB: `main` must return `int`" }
    else
    Id.run do
      let mut m := prep.baseMem
      -- Allocate argv strings + NULL-terminated char* array
      let mut ptrVals : List Val := []
      for arg in cfg.argv do
        let (bid, m') := m.allocString .rw .stack arg
        let blk := m'.blocks.get! bid
        m := m'
        ptrVals := ptrVals ++ [.ptr bid 0 (FastMem.fullSubObj blk)]
      ptrVals := ptrVals ++ [.null]
      let arrSz := ptrVals.length * 8
      let (argvBlk, m1) := m.alloc arrSz 8 .rw .stack (fun _ => .byte 0)
      m := m1
      let mut idx := 0
      for pv in ptrVals do
        let bs := (Mem.encodeVal (.ptr (.int .i8)) pv).getD (List.replicate 8 (.byte 0))
        m := (m.writeBytes argvBlk (Int64.ofInt (idx * 8)) ⟨0, arrSz, Nat.zero_le _⟩ bs).getD m
        idx := idx + 1
      let mainArgs : List Val :=
        if mainFn.params.isEmpty then []
        else [.int .i32 (BitVec.ofInt 32 cfg.argv.length), .ptr argvBlk 0 ⟨0, arrSz, Nat.zero_le _⟩]
      -- Setup CliOS
      let mut streams : Std.HashMap BlockId CliStream := {}
      streams := streams.insert prep.stdinBlk { fd := 0, data := cfg.stdinData, writable := false, stdKind := some 0 }
      streams := streams.insert prep.stdoutBlk { fd := 1, writable := true, stdKind := some 1 }
      streams := streams.insert prep.stderrBlk { fd := 2, writable := true, stdKind := some 2 }
      let mut fdToStream : Std.HashMap Int32 BlockId := {}
      fdToStream := fdToStream.insert 0 prep.stdinBlk
      fdToStream := fdToStream.insert 1 prep.stdoutBlk
      fdToStream := fdToStream.insert 2 prep.stderrBlk
      let mut roMap : Std.HashMap String ByteArray := {}
      for (p, data) in cfg.roFiles do
        roMap := roMap.insert p data
      let mut envMap : Std.HashMap String String := {}
      for (k, v) in cfg.envVars do
        envMap := envMap.insert k v
      let os0 : CliOS := {
        errnoBlk := prep.errnoBlk
        streams, fdToStream
        roFiles := roMap
        validDirs := cfg.validDirs
        envVars := envMap
      }
      -- Push initial main frame
      match m.pushFrame with
      | none => return { ubMsg? := some "initial stack overflow" }
      | some m2 =>
        match allocFastLocals prep.ip m2 mainFn.locals {} [] with
        | none => return { ubMsg? := some "main local alloc failed" }
        | some (addrLocs, sBlks, m3) =>
          let ltys := mainFn.params.foldl (fun acc (n, t) => acc.insert n t)
            (mainFn.locals.foldl (fun acc d => acc.insert d.name d.ty) {})
          let locs := ((mainFn.params.map (·.1)).zip (mainArgs.take mainFn.params.length)).foldl
            (fun acc (n, v) => acc.insert n v) {}
          let fr0 : FastFrame := {
            fnSym := mainFn.sym
            retTy := mainFn.retTy
            localTys := ltys
            locals := locs
            addrLocals := addrLocs
            stackBlks := sBlks
            vaArgs := []
            retDst? := none
            rest := []
          }
          let mut st : FastRunState := .running mainFn.body [fr0] m3 os0
          let mut steps := 0
          for _ in [0:fuel] do
            match st with
            | .returned (.int .i32 bv) _ os =>
              return { exitCode? := some bv.toInt, steps, stdout := os.stdoutBuf, stderr := os.stderrBuf, writtenFiles := os.writtenFiles.toList }
            | .returned _ _ os =>
              return { exitCode? := some 0, steps, stdout := os.stdoutBuf, stderr := os.stderrBuf, writtenFiles := os.writtenFiles.toList }
            | .running _ _ _ osCur =>
              steps := steps + 1
              match stepFast prep.ip pol st with
              | .error msg =>
                return { ubMsg? := some msg, steps, stdout := osCur.stdoutBuf, stderr := osCur.stderrBuf, writtenFiles := osCur.writtenFiles.toList }
              | .ok st' => st := st'
          match st with
          | .returned (.int .i32 bv) _ os =>
            return { exitCode? := some bv.toInt, steps, stdout := os.stdoutBuf, stderr := os.stderrBuf, writtenFiles := os.writtenFiles.toList }
          | .returned _ _ os =>
            return { exitCode? := some 0, steps, stdout := os.stdoutBuf, stderr := os.stderrBuf, writtenFiles := os.writtenFiles.toList }
          | .running _ _ _ osCur =>
            return { outOfFuel := true, steps, stdout := osCur.stdoutBuf, stderr := osCur.stderrBuf, writtenFiles := osCur.writtenFiles.toList }

end Semantics.CliExec
