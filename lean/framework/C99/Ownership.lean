import C99

/-!
# Safety-Only Memory and Ownership Predicates (`Spec.Memory`)

Application-agnostic separation, bounds, alignment, C-string, and heap-frame
predicates over `C99.Mem` shared by `curl-cli`, `libcurl`, and all other
verified C99 and x86-64 libraries.
-/

namespace Spec

open C99

/-- Abstract predicate classifying component-owned heap blocks. -/
abbrev BlockSet := BlockId → Prop

def DisjointSets (a b : BlockSet) : Prop := ∀ x, ¬ (a x ∧ b x)

def UnionSets (a b : BlockSet) : BlockSet := fun x => a x ∨ b x

def EmptySet : BlockSet := fun _ => False

def PtrBlock : Val → Option BlockId
  | .ptr b _ => some b
  | _ => none

def ZeroPtr (p : Val) : Prop :=
  ∃ b, p = .ptr b 0

def PtrDisjoint (p q : Val) : Prop :=
  ∀ b, PtrBlock p = some b → PtrBlock q ≠ some b

def DisjointFrom (p : Val) (owned : BlockSet) : Prop :=
  ∀ b, PtrBlock p = some b → ¬ owned b

def writes (ps : List Val) : BlockSet :=
  fun b => ∃ p ∈ ps, PtrBlock p = some b

/-- Readable byte slice `[p, p + len)` in `m` with initialized concrete bytes. -/
def Readable (m : Mem) (p : Val) (len : Nat) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ Mem.inBounds blk off len = true ∧
    ∀ i < len, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte

/-- Writable byte slice `[p, p + len)` in `m`. -/
def Writable (m : Mem) (p : Val) (len : Nat) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk off len = true

def OptReadable (m : Mem) (p : Val) (len : Nat) : Prop :=
  (p = .null ∧ len = 0) ∨ Readable m p len

def OptWritable (m : Mem) (p : Val) (len : Nat) : Prop :=
  (p = .null ∧ len = 0) ∨ Writable m p len

/-- Aligned, writable storage cell of C type `ty`. -/
def TypedCell (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk off (sizeofTy tags ty) = true ∧
    Mem.isAligned blk off (alignofTy tags ty) = true

/-- NUL-terminated readable C string at `p`. -/
def CString (m : Mem) (p : Val) : Prop :=
  ∃ b off len, p = .ptr b off ∧ m.strlenAt b off = some len

def OptCString (m : Mem) (p : Val) : Prop :=
  p = .null ∨ CString m p

/-- Format string safe for `vsnprintf`/`snprintf` (NUL-terminated, no `%n`). -/
def SafeFmtString (m : Mem) (p : Val) : Prop :=
  ∃ b off, p = .ptr b off ∧ Libc.printfFmtOk m b off

/-- Pre-existing blocks outside `allowed` are preserved; new blocks outside
`allowed` may only be read-only global string literals (`strerror`, etc.). -/
def FramePreserved (m m' : Mem) (allowed : BlockSet) : Prop :=
  (∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) ∧
  (∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
    blk.kind = .global ∧ blk.perm = .ro)

/-- Every newly allocated heap block in `m'` is tracked in `owned'`. -/
def NoHeapLeak (m m' : Mem) (owned' : BlockSet) : Prop :=
  ∀ b blk, m'.blocks b = some blk → blk.kind = .heap → (m.blocks b).isSome ∨ owned' b

theorem FramePreserved.mono {m m' : Mem} {a b : BlockSet}
    (h : FramePreserved m m' a) (hsub : ∀ x, a x → b x) : FramePreserved m m' b :=
  ⟨fun x hx hnb => h.1 x hx (fun ha => hnb (hsub x ha)),
   fun x blk hnone hsome hnb => h.2 x blk hnone hsome (fun ha => hnb (hsub x ha))⟩

theorem NoHeapLeak.mono {m m' : Mem} {a b : BlockSet}
    (h : NoHeapLeak m m' a) (hsub : ∀ x, a x → b x) : NoHeapLeak m m' b :=
  fun x blk hx hk => match h x blk hx hk with
    | Or.inl hpre => Or.inl hpre
    | Or.inr ha => Or.inr (hsub x ha)

end Spec
