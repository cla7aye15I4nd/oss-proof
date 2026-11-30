import C99.Logic.SafeN
import C99.Logic.Heap
import C99.Logic.Spec
import C99.Logic.Scalar
import C99.Logic.Slot
import C99.Logic.Rules
import C99.Logic.Bytes
import C99.Logic.Flow
import C99.Logic.Arr
import C99.Logic.Struct
import C99.Logic.BitField
import C99.Logic.Layout
import C99.Logic.Kinds
import C99.Logic.LibcSpecs
import C99.Logic.CStr
import C99.Logic.Lend
import C99.Logic.HeapArr
import C99.Logic.Arith
import C99.Logic.Tactic
import C99.Logic.IntOps
import C99.Logic.Members
import C99.Logic.Buf
import C99.Logic.ObjPtr
import C99.Logic.Alloc
import C99.Logic.Lit
import C99.Logic.Calls
import C99.Logic.Global
import C99.Logic.ArrOff
import C99.Logic.Perm

/-!
# Safety Logic for `C99.Sem` (`C99.Logic`)

Step-indexed safety (`SafeN`), ownership heaplets and the symbolic state (`St`), the
spec table with whole-program validity (`table_valid`) and adequacy to the trusted
`C99.Sem.Safe` (`entry_safe`), scalar slots, the symbolic-execution rules, read-only byte buffers, owned arrays, ownership
specs for the libc model, struct objects (owned and read-only) with member access, and the `c_steps` executor. Nothing in this directory is
part of the trusted base.
-/

namespace C99.Logic

open C99 C99.Sem

/-- The program determined by a list of translation units: tags, function bodies and
prototypes are computed from the units; the global environment and per-function
statics are supplied by initialisation. -/
def mkProg (tus : List TU) (gEnv : Env) (st : String → Env) : Prog :=
  { progOfTUs tus with globalEnv := gEnv, fnStatics := st }

/-! `enumConst?` does not reduce in the kernel, so "this function name is not an
enumeration constant" cannot be computed directly for a unit that declares enumerations.
`enumNames` does reduce: the fact is `enumConst?_eq_none (by decide)`. -/

/-- The enumeration constants a type environment declares. -/
def enumNames : TypeEnv → List String
  | [] => []
  | (_, .enumDef items _) :: rest => items.map (·.1) ++ enumNames rest
  | _ :: rest => enumNames rest

theorem enumConst?_scan_none (rest : TypeEnv) (x : String) :
    ∀ (items : List (String × Option Int)) (nv : Int), x ∉ items.map (·.1) →
      enumConst?.scan rest x nv items = enumConst? rest x
  | [], _, _ => by simp [enumConst?.scan]
  | (k, v?) :: tl, nv, h => by
    have hk : (k == x) = false := by
      apply beq_false_of_ne
      intro hkx
      exact h (by simp [hkx])
    have htl : x ∉ tl.map (·.1) := fun hm => h (by simp at hm ⊢; exact .inr hm)
    simp only [enumConst?.scan, hk, Bool.false_eq_true, ↓reduceIte]
    exact enumConst?_scan_none rest x tl _ htl

/-- A name that is not among the enumeration constants denotes none. -/
theorem enumConst?_eq_none {x : String} : ∀ {tags : TypeEnv}, x ∉ enumNames tags →
    enumConst? tags x = none
  | [], _ => by simp [enumConst?]
  | (_, .enumDef items _) :: rest, h => by
    have h1 : x ∉ items.map (·.1) := fun hm => h (by simp [enumNames] at hm ⊢; exact .inl hm)
    have h2 : x ∉ enumNames rest := fun hm => h (by simp [enumNames]; exact .inr hm)
    simp only [enumConst?]
    rw [enumConst?_scan_none rest x items 0 h1]
    exact enumConst?_eq_none h2
  | (_, .structDef _ _) :: rest, h => by
    simp only [enumConst?]
    exact enumConst?_eq_none (by simpa [enumNames] using h)
  | (_, .unionDef _ _) :: rest, h => by
    simp only [enumConst?]
    exact enumConst?_eq_none (by simpa [enumNames] using h)

end C99.Logic
