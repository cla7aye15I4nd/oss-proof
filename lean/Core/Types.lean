import Std.Data.TreeMap

/-!
# Core LP64 Types, Layout, and Allocator Domains (`Core.Types`)

Project-agnostic, semantics-independent type vocabulary shared by Surface C,
Core-IR, the opaque program-logic interface, and the operational semantics.
-/

namespace Core

/-- Fixed-width integer kinds on x86-64 Linux LP64. -/
inductive IntKind where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64 | i128 | u128
  deriving DecidableEq, Repr, Inhabited

namespace IntKind

def bits : IntKind → Nat
  | .i8 | .u8     => 8
  | .i16 | .u16   => 16
  | .i32 | .u32   => 32
  | .i64 | .u64   => 64
  | .i128 | .u128 => 128

def bytes (k : IntKind) : Nat := k.bits / 8

def signed : IntKind → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 => true
  | .u8 | .u16 | .u32 | .u64 | .u128 => false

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
  deriving DecidableEq, Repr, Inhabited

namespace FloatKind

def bytes : FloatKind → Nat
  | .f32 => 4
  | .f64 => 8

end FloatKind

/-- Allocator / lifetime domain tag. Prevents cross-allocator `free`
and distinguishes stack/global/heap lifetimes explicitly. -/
inductive AllocDomain where
  | stack
  | global
  | libcHeap
  | customHeap (tag : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Translation-unit identifier for internal (`static`) linkage scoping. -/
abbrev TUId := String

/-- Linkage-scoped symbol reference: `none` = external linkage, `some tu` = TU-local `static`. -/
structure SymRef where
  tu? : Option TUId := none
  name : String
  deriving DecidableEq, Repr, Inhabited, BEq

def SymRef.cmp (a b : SymRef) : Ordering :=
  (compare a.name b.name).then <|
    match a.tu?, b.tu? with
    | none, none => .eq | none, some _ => .lt | some _, none => .gt | some x, some y => compare x y

instance : Ord SymRef := ⟨SymRef.cmp⟩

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
  def CTy.decEq (a b : CTy) : Decidable (a = b) := by
    cases a <;> cases b <;> first | exact isTrue rfl | (apply isFalse; intro h; cases h; done) | skip
    · rename_i k1 k2; exact if h : k1 = k2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.int.inj he))
    · rename_i k1 k2; exact if h : k1 = k2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.flt.inj he))
    · rename_i t1 t2; exact match CTy.decEq t1 t2 with | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (fun he => h (CTy.ptr.inj he))
    · rename_i r1 p1 v1 r2 p2 v2; exact match CTy.decEq r1 r2, CTy.decEqList p1 p2, _root_.decEq v1 v2 with
        | isTrue hr, isTrue hp, isTrue hv => isTrue (by subst hr hp hv; rfl)
        | isFalse hr, _, _ => isFalse (fun he => hr (CTy.fnPtr.inj he).1)
        | _, isFalse hp, _ => isFalse (fun he => hp (CTy.fnPtr.inj he).2.1)
        | _, _, isFalse hv => isFalse (fun he => hv (CTy.fnPtr.inj he).2.2)
    · rename_i t1 n1 t2 n2; exact match CTy.decEq t1 t2, _root_.decEq n1 n2 with
        | isTrue ht, isTrue hn => isTrue (by subst ht hn; rfl)
        | isFalse ht, _ => isFalse (fun he => ht (CTy.array.inj he).1)
        | _, isFalse hn => isFalse (fun he => hn (CTy.array.inj he).2)
    · rename_i s1 s2; exact if h : s1 = s2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.structTy.inj he))
    · rename_i s1 s2; exact if h : s1 = s2 then isTrue (h ▸ rfl) else isFalse (fun he => h (CTy.unionTy.inj he))
    · rename_i t1 t2; exact match CTy.decEq t1 t2 with | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (fun he => h (CTy.const_.inj he))
  def CTy.decEqList : (xs ys : List CTy) → Decidable (xs = ys)
    | [], [] => isTrue rfl | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys => match CTy.decEq x y, CTy.decEqList xs ys with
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

def hasConst : CTy → Bool
  | .const_ _ => true
  | .array t _ => t.hasConst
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

/-- Program-wide type layout environment (`Std.TreeMap` for O(log N) lookup + kernel `rfl`). -/
abbrev TypeEnv := Std.TreeMap String RecordLayout

def TypeEnv.ofList (rs : List RecordLayout) : TypeEnv :=
  rs.foldl (fun m r => m.insertIfNew r.tag r) {}

def lookupRecord? (tags : TypeEnv) (tag : String) : Option RecordLayout :=
  tags[tag]?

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
