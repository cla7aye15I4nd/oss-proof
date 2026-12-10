import Core.Types

/-!
# Runtime Values and IEEE-754 Float Classification (`Semantics.Value`)

Part of the private `Semantics/` layer. Upper proofs NEVER import this module directly.
- Exact fixed-width `BitVec` integers;
- Explicit IEEE-754 float classification (`FloatVal`: finite / NaN / ±Inf) so
  float-to-int overflow UB and float division-by-zero are faithfully captured;
- Subobject-bounded pointers (`SubObj := lo..hi` inside a `BlockId`);
- Typed function pointers carrying their `CTy` signature; struct/union values as their bytes (`Val.agg`).
-/

namespace Semantics

open Core

abbrev BlockId := Nat

/-- Subobject byte range `[lo, hi]` within a block (pointer arithmetic
is bounded by the subobject / array member, not only the enclosing allocation). -/
structure SubObj where
  lo : Nat
  hi : Nat
  loLeHi : lo ≤ hi
  deriving DecidableEq, Repr

instance : Inhabited SubObj := ⟨⟨0, 0, Nat.le_refl 0⟩⟩

/-- IEEE-754 float representation preserving bit pattern and exact special-value class. -/
structure FloatVal where
  kind : FloatKind
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace FloatVal

def isNaN (f : FloatVal) : Bool :=
  match f.kind with
  | .f32 =>
    let exp := (f.bits.toNat >>> 23) &&& 0xFF
    let frac := f.bits.toNat &&& 0x7FFFFF
    exp == 0xFF && frac != 0
  | .f64 =>
    let exp := (f.bits.toNat >>> 52) &&& 0x7FF
    let frac := f.bits.toNat &&& 0xFFFFFFFFFFFFF
    exp == 0x7FF && frac != 0

def isInf (f : FloatVal) : Bool :=
  match f.kind with
  | .f32 =>
    let exp := (f.bits.toNat >>> 23) &&& 0xFF
    let frac := f.bits.toNat &&& 0x7FFFFF
    exp == 0xFF && frac == 0
  | .f64 =>
    let exp := (f.bits.toNat >>> 52) &&& 0x7FF
    let frac := f.bits.toNat &&& 0xFFFFFFFFFFFFF
    exp == 0x7FF && frac == 0

def isFinite (f : FloatVal) : Bool := !f.isNaN && !f.isInf

/-- Exact integer truncation of an IEEE-754 float, returning `none` for NaN/Inf.
Used to check C17 §6.3.1.4 float-to-integer conversion UB. -/
def truncToInt? (f : FloatVal) : Option Int :=
  if !f.isFinite then none
  else
    let (sign, expBits, fracBits, bias, mantBits) :=
      match f.kind with
      | .f32 =>
        ((f.bits.toNat >>> 31) &&& 1,
         (f.bits.toNat >>> 23) &&& 0xFF,
         f.bits.toNat &&& 0x7FFFFF,
         127, 23)
      | .f64 =>
        ((f.bits.toNat >>> 63) &&& 1,
         (f.bits.toNat >>> 52) &&& 0x7FF,
         f.bits.toNat &&& 0xFFFFFFFFFFFFF,
         1023, 52)
    if expBits == 0 then some 0
    else
      let e : Int := (expBits : Int) - bias
      if e < 0 then some 0
      else
        let sig : Nat := (1 <<< mantBits) + fracBits
        let mag : Nat :=
          if e.toNat ≥ mantBits then sig <<< (e.toNat - mantBits)
          else sig >>> (mantBits - e.toNat)
        some (if sign == 1 then -(mag : Int) else (mag : Int))

def toFloat (f : FloatVal) : Float :=
  match f.kind with | .f64 => Float.ofBits f.bits | .f32 => (Float32.ofBits f.bits.toUInt32).toFloat

def ofFloat : FloatKind → Float → FloatVal
  | .f64, x => ⟨.f64, x.toBits⟩ | .f32, x => ⟨.f32, x.toFloat32.toBits.toUInt64⟩

def ofInt : FloatKind → Int → FloatVal
  | .f64, v => ⟨.f64, (Float.ofInt v).toBits⟩ | .f32, v => ⟨.f32, (Float32.ofInt v).toBits.toUInt64⟩

def neg (f : FloatVal) : FloatVal :=
  match f.kind with
  | .f64 => ⟨.f64, (-Float.ofBits f.bits).toBits⟩
  | .f32 => ⟨.f32, (-Float32.ofBits f.bits.toUInt32).toBits.toUInt64⟩

def isTruthy (f : FloatVal) : Bool := f.toFloat != 0.0

end FloatVal

/-- Individual memory bytes supporting untyped byte copying, partial bit-field init, and pointer fragments. -/
inductive MemByte where
  | undef
  | byte (b : UInt8)
  | bits (mask : UInt8) (val : UInt8)
  | ptrFrag (b : BlockId) (off : Int64) (sub : SubObj) (idx : Fin 8)
  | fnFrag (sym : SymRef) (sig : CTy) (idx : Fin 8)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime C values on LP64. -/
inductive Val where
  | undef
  | void
  | bool (b : Bool)
  | int (k : IntKind) (v : BitVec k.bits)
  | flt (f : FloatVal)
  | ptr (b : BlockId) (off : Int64) (sub : SubObj)
  | null
  | fnPtr (sym : SymRef) (sig : CTy)
  | agg (bytes : List MemByte) -- a struct or union object: its bytes, `.undef` and pointer fragments included
  deriving DecidableEq, Repr, Inhabited

end Semantics
