/-!
# Core LP64 Types, Layout, and Allocator Domains (`Core.Types`)

Project-agnostic, semantics-independent type vocabulary shared by Surface C,
Core-IR, the opaque program-logic interface, and the operational semantics.
-/

namespace Core

/-- Fixed-width integer kinds on x86-64 Linux LP64. -/
inductive IntKind where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace IntKind

def bits : IntKind → Nat
  | .i8 | .u8   => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

def bytes (k : IntKind) : Nat := k.bits / 8

def signed : IntKind → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def minVal (k : IntKind) : Int :=
  if k.signed then -(2 ^ (k.bits - 1) : Int) else 0

def maxVal (k : IntKind) : Int :=
  if k.signed then (2 ^ (k.bits - 1) : Int) - 1 else (2 ^ k.bits : Int) - 1

def inRange (k : IntKind) (v : Int) : Bool :=
  decide (k.minVal ≤ v ∧ v ≤ k.maxVal)

/-- C integer promotions (C17 §6.3.1.1): types narrower than `int` promote to `int`. -/
def promote : IntKind → IntKind
  | .i8 | .u8 | .i16 | .u16 => .i32
  | k => k

/-- Usual arithmetic conversions for LP64 integer kinds (C17 §6.3.1.8). -/
def usualArith (k1 k2 : IntKind) : IntKind :=
  let a := k1.promote
  let b := k2.promote
  if a == b then a
  else if a.signed == b.signed then
    if a.bits ≥ b.bits then a else b
  else
    let (u, s) := if a.signed then (b, a) else (a, b)
    if u.bits ≥ s.bits then u
    else if s.bits > u.bits then s
    else u

end IntKind

/-- IEEE-754 floating-point kinds. -/
inductive FloatKind where
  | f32 | f64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FloatKind

def bytes : FloatKind → Nat
  | .f32 => 4
  | .f64 => 8

end FloatKind

/-- Allocator / lifetime domain tag. Prevents cross-allocator free (e.g., curl F-01)
and distinguishes stack/global/heap lifetimes explicitly. -/
inductive AllocDomain where
  | stack
  | global
  | libcHeap
  | customHeap (tag : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Translation-unit identifier for internal (`static`) linkage scoping (fixes M10). -/
abbrev TUId := String

/-- Linkage-scoped symbol reference: `none` = external linkage, `some tu` = TU-local `static`. -/
structure SymRef where
  tu? : Option TUId := none
  name : String
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Core C types on LP64. -/
inductive CTy where
  | void
  | bool
  | int (k : IntKind)
  | flt (k : FloatKind)
  | ptr (elem : CTy)
  | fnPtr (ret : CTy) (params : List CTy) (variadic : Bool)
  | array (elem : CTy) (len : Nat)
  | structTy (tag : String)
  | unionTy (tag : String)
  | const_ (inner : CTy)
  deriving Repr, Inhabited

mutual
  def CTy.decEq : (a b : CTy) → Decidable (a = b)
    | .void, .void => isTrue rfl
    | .bool, .bool => isTrue rfl
    | .int k1, .int k2 =>
      if h : k1 = k2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.int.inj he))
    | .flt k1, .flt k2 =>
      if h : k1 = k2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.flt.inj he))
    | .ptr t1, .ptr t2 =>
      match CTy.decEq t1 t2 with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun he => h (CTy.ptr.inj he))
    | .fnPtr r1 p1 v1, .fnPtr r2 p2 v2 =>
      match CTy.decEq r1 r2, CTy.decEqList p1 p2, _root_.decEq v1 v2 with
      | isTrue hr, isTrue hp, isTrue hv => isTrue (by subst hr hp hv; rfl)
      | isFalse hr, _, _ => isFalse (fun he => hr (CTy.fnPtr.inj he).1)
      | _, isFalse hp, _ => isFalse (fun he => hp (CTy.fnPtr.inj he).2.1)
      | _, _, isFalse hv => isFalse (fun he => hv (CTy.fnPtr.inj he).2.2)
    | .array t1 n1, .array t2 n2 =>
      match CTy.decEq t1 t2, _root_.decEq n1 n2 with
      | isTrue ht, isTrue hn => isTrue (by subst ht hn; rfl)
      | isFalse ht, _ => isFalse (fun he => ht (CTy.array.inj he).1)
      | _, isFalse hn => isFalse (fun he => hn (CTy.array.inj he).2)
    | .structTy s1, .structTy s2 =>
      if h : s1 = s2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.structTy.inj he))
    | .unionTy s1, .unionTy s2 =>
      if h : s1 = s2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.unionTy.inj he))
    | .const_ t1, .const_ t2 =>
      match CTy.decEq t1 t2 with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun he => h (CTy.const_.inj he))
    | .void, .bool | .void, .int _ | .void, .flt _ | .void, .ptr _ | .void, .fnPtr _ _ _
    | .void, .array _ _ | .void, .structTy _ | .void, .unionTy _ | .void, .const_ _
    | .bool, .void | .bool, .int _ | .bool, .flt _ | .bool, .ptr _ | .bool, .fnPtr _ _ _
    | .bool, .array _ _ | .bool, .structTy _ | .bool, .unionTy _ | .bool, .const_ _
    | .int _, .void | .int _, .bool | .int _, .flt _ | .int _, .ptr _ | .int _, .fnPtr _ _ _
    | .int _, .array _ _ | .int _, .structTy _ | .int _, .unionTy _ | .int _, .const_ _
    | .flt _, .void | .flt _, .bool | .flt _, .int _ | .flt _, .ptr _ | .flt _, .fnPtr _ _ _
    | .flt _, .array _ _ | .flt _, .structTy _ | .flt _, .unionTy _ | .flt _, .const_ _
    | .ptr _, .void | .ptr _, .bool | .ptr _, .int _ | .ptr _, .flt _ | .ptr _, .fnPtr _ _ _
    | .ptr _, .array _ _ | .ptr _, .structTy _ | .ptr _, .unionTy _ | .ptr _, .const_ _
    | .fnPtr _ _ _, .void | .fnPtr _ _ _, .bool | .fnPtr _ _ _, .int _ | .fnPtr _ _ _, .flt _
    | .fnPtr _ _ _, .ptr _ | .fnPtr _ _ _, .array _ _ | .fnPtr _ _ _, .structTy _
    | .fnPtr _ _ _, .unionTy _ | .fnPtr _ _ _, .const_ _
    | .array _ _, .void | .array _ _, .bool | .array _ _, .int _ | .array _ _, .flt _
    | .array _ _, .ptr _ | .array _ _, .fnPtr _ _ _ | .array _ _, .structTy _
    | .array _ _, .unionTy _ | .array _ _, .const_ _
    | .structTy _, .void | .structTy _, .bool | .structTy _, .int _ | .structTy _, .flt _
    | .structTy _, .ptr _ | .structTy _, .fnPtr _ _ _ | .structTy _, .array _ _
    | .structTy _, .unionTy _ | .structTy _, .const_ _
    | .unionTy _, .void | .unionTy _, .bool | .unionTy _, .int _ | .unionTy _, .flt _
    | .unionTy _, .ptr _ | .unionTy _, .fnPtr _ _ _ | .unionTy _, .array _ _
    | .unionTy _, .structTy _ | .unionTy _, .const_ _
    | .const_ _, .void | .const_ _, .bool | .const_ _, .int _ | .const_ _, .flt _
    | .const_ _, .ptr _ | .const_ _, .fnPtr _ _ _ | .const_ _, .array _ _
    | .const_ _, .structTy _ | .const_ _, .unionTy _ =>
      isFalse (fun h => by cases h)

  def CTy.decEqList : (xs ys : List CTy) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match CTy.decEq x y, CTy.decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by subst hx hxs; rfl)
      | isFalse hx, _ => isFalse (fun h => hx (List.cons.inj h).1)
      | _, isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)
end

instance : DecidableEq CTy := CTy.decEq

namespace CTy

def unqual : CTy → CTy
  | .const_ t => t.unqual
  | t => t

def isConst : CTy → Bool
  | .const_ _ => true
  | _ => false

def isVoid (t : CTy) : Bool :=
  match t.unqual with
  | .void => true
  | _ => false

def isPtr (t : CTy) : Bool :=
  match t.unqual with
  | .ptr _ => true
  | _ => false

def intKind? (t : CTy) : Option IntKind :=
  match t.unqual with
  | .int k => some k
  | _ => none

end CTy

/-- Record field layout computed directly from Clang ABI layout and verified by `_Static_assert`. -/
structure FieldLayout where
  name : String
  offset : Nat
  ty : CTy
  bitOffset? : Option (Nat × Nat) := none -- (bitShift, bitWidth)
  deriving DecidableEq, Repr, Inhabited

/-- Record layout (struct or union) with explicit verified size and alignment. -/
structure RecordLayout where
  tag : String
  isUnion : Bool
  size : Nat
  align : Nat
  fields : List FieldLayout
  deriving DecidableEq, Repr, Inhabited

/-- Program-wide type layout environment. -/
abbrev TypeEnv := List RecordLayout

def lookupRecord? (tags : TypeEnv) (tag : String) : Option RecordLayout :=
  tags.find? (·.tag == tag)

def fieldLayout? (tags : TypeEnv) (tag fld : String) : Option FieldLayout := do
  let recLayout ← lookupRecord? tags tag
  recLayout.fields.find? (·.name == fld)

def sizeofTy (tags : TypeEnv) : CTy → Nat
  | .void => 0
  | .bool => 1
  | .int k => k.bytes
  | .flt k => k.bytes
  | .ptr _ => 8
  | .fnPtr _ _ _ => 8
  | .array elem n => n * sizeofTy tags elem
  | .structTy tag | .unionTy tag =>
    match lookupRecord? tags tag with
    | some r => r.size
    | none => 0
  | .const_ t => sizeofTy tags t

def alignofTy (tags : TypeEnv) : CTy → Nat
  | .void => 1
  | .bool => 1
  | .int k => k.bytes
  | .flt k => k.bytes
  | .ptr _ => 8
  | .fnPtr _ _ _ => 8
  | .array elem _ => alignofTy tags elem
  | .structTy tag | .unionTy tag =>
    match lookupRecord? tags tag with
    | some r => max 1 r.align
    | none => 1
  | .const_ t => alignofTy tags t

/-- `PTRDIFF_MAX + 1` on LP64 (`2^63`). Every object size must be strictly below this limit. -/
def ptrDiffLimit : Nat := 2 ^ 63

end Core
