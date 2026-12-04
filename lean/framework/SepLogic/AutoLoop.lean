import Lean
import SepLogic.AutoWrap
import SepLogic.CStr
import SepLogic.ArrOff

/-!
# Automated Single-Loop Invariant Synthesis & Verification Tactics (`SepLogic.AutoLoop`)

Class 3 deterministic tactics for step-indexed separation logic (`C99.Logic`) that automate
small-footprint verification of single-loop C99 functions over read-only frame arrays (`FArr`),
NUL-terminated C strings (`CStr`), and owned mutable arrays (`arr`):

- **Representation predicates & prefix properties**: `PrefixInit`, `PrefixEq`, and `setAt`
  preservation lemmas for bounded buffer initialization and fills.
- **Loop-invariant parameter structures**: `CountedU64`, `CountedAccU64`, `CountedU32`,
  `CountedAccU32`, `CountdownPtrU64`, `CstrCursor`, `CstrIdxU64`, `FillU64`, `CopyU64`,
  `FillU32`, `CopyU32` — storing the exact runtime slot/array values alongside linear bounds so
  symbolic heaps match loop invariants definitionally (`rfl`) at entry and back-edges.
- **Symbolic execution extensions**: `SafeN.farr_index`, `SafeN.farr_index_int`,
  `SafeN.u64_add_assign`, `SafeN.u32_add_assign`, `castVal_int_any`, and loop-head-respecting
  `c_loop_step` / `c_loop_steps`.
- **Automatic invariant synthesis & compound provers**:
  - `c_loop_counted_scan`: counted read-only array/byte scans (indexed `for (i = 0; i < n; i++)`
    with optional accumulator, and countdown pointer scans `for (; n; n--) ... *s++ ...`).
  - `c_loop_cstr_scan`: NUL-terminated string scans (`while (*s) s++;`, `strlen`-style cursor
    differences, `str_is_ascii`-style early exits, and indexed `while (s[i]) i++;`).
  - `c_loop_buf_fill`: bounded prefix fill (`for (i = 0; i < n; i++) dst[i] = v;`), proving both
    memory safety and `PrefixEq`.
  - `c_loop_buf_copy`: bounded prefix copy (`for (i = 0; i < n; i++) dst[i] = src[i];`), proving
    both memory safety and `PrefixInit`.
  - `c_loop_scan`: unified Class 3 dispatcher.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Prefix initialization & fill predicates on owned arrays -/

/-- Every element in `[0, k)` of an owned array is initialized. -/
def PrefixInit (vals : Nat → Option Val) (k : Nat) : Prop :=
  ∀ j, j < k → ∃ x, vals j = some x

/-- Every element in `[0, k)` of an owned array holds `v`. -/
def PrefixEq (vals : Nat → Option Val) (k : Nat) (v : Val) : Prop :=
  ∀ j, j < k → vals j = some v

theorem PrefixInit.zero (vals : Nat → Option Val) : PrefixInit vals 0 :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem PrefixEq.zero (vals : Nat → Option Val) (v : Val) : PrefixEq vals 0 v :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem PrefixEq.toInit {vals : Nat → Option Val} {k : Nat} {v : Val}
    (h : PrefixEq vals k v) : PrefixInit vals k :=
  fun j hj => ⟨v, h j hj⟩

theorem PrefixInit.step {vals : Nat → Option Val} {k : Nat} {x : Val}
    (h : PrefixInit vals k) : PrefixInit (setAt vals k (some x)) (k + 1) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; exact ⟨x, setAt_same vals j (some x)⟩
  · rw [setAt_ne vals (some x) hjk]; exact h j (by omega)

theorem PrefixEq.step {vals : Nat → Option Val} {k : Nat} {v : Val}
    (h : PrefixEq vals k v) : PrefixEq (setAt vals k (some v)) (k + 1) v := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; exact setAt_same vals j (some v)
  · rw [setAt_ne vals (some v) hjk]; exact h j (by omega)

theorem PrefixInit.of_eq {vals : Nat → Option Val} {k1 k2 : Nat}
    (h : PrefixInit vals k1) (heq : k1 = k2) : PrefixInit vals k2 :=
  heq ▸ h

theorem PrefixEq.of_eq {vals : Nat → Option Val} {k1 k2 : Nat} {v : Val}
    (h : PrefixEq vals k1 v) (heq : k1 = k2) : PrefixEq vals k2 v :=
  heq ▸ h

/-! ## BitVec counter arithmetic lemmas -/

theorem bv64_add_one_toNat {a : BitVec 64} (hlt : a.toNat + 1 < 2 ^ 64) :
    (a + BitVec.ofInt 64 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add]
  have h1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
  rw [h1, Nat.mod_eq_of_lt hlt]

theorem bv64_add_one_toNat_of_lt {a n : BitVec 64} (hlt : a.toNat < n.toNat) :
    (a + BitVec.ofInt 64 1).toNat = a.toNat + 1 :=
  bv64_add_one_toNat (by have := n.isLt; omega)

theorem bv64_add_one_le {a n : BitVec 64} (hlt : a.toNat < n.toNat) :
    (a + BitVec.ofInt 64 1).toNat ≤ n.toNat := by
  rw [bv64_add_one_toNat_of_lt hlt]
  omega

theorem bv64_sub_one_toNat {a : BitVec 64} (hpos : 0 < a.toNat) :
    (a + BitVec.ofInt 64 (-1)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_add]
  have hm1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  have ha := a.isLt
  rw [hm1]
  have h1 : a.toNat + (2 ^ 64 - 1) = (a.toNat - 1) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv32_add_one_toNat {a : BitVec 32} (hlt : a.toNat + 1 < 2 ^ 32) :
    (a + BitVec.ofInt 32 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add]
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  rw [h1, Nat.mod_eq_of_lt hlt]

theorem bv32_add_one_toNat_of_lt {a n : BitVec 32} (hlt : a.toNat < n.toNat) :
    (a + BitVec.ofInt 32 1).toNat = a.toNat + 1 :=
  bv32_add_one_toNat (by have := n.isLt; omega)

theorem bv32_add_one_le {a n : BitVec 32} (hlt : a.toNat < n.toNat) :
    (a + BitVec.ofInt 32 1).toNat ≤ n.toNat := by
  rw [bv32_add_one_toNat_of_lt hlt]
  omega

theorem bv32_sub_one_toNat {a : BitVec 32} (hpos : 0 < a.toNat) :
    (a + BitVec.ofInt 32 (-1)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_add]
  have hm1 : (BitVec.ofInt 32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  have ha := a.isLt
  rw [hm1]
  have h1 : a.toNat + (2 ^ 32 - 1) = (a.toNat - 1) + 2 ^ 32 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv64_zero_toNat : (0#64 : BitVec 64).toNat = 0 := rfl
theorem bv32_zero_toNat : (0#32 : BitVec 32).toNat = 0 := rfl

/-! ## Loop-invariant parameter structures -/

/-- Counted `unsigned long` (`size_t`) loop state: `0 ≤ i ≤ n`. -/
structure CountedU64 (n : BitVec 64) where
  i : BitVec 64
  hle : i.toNat ≤ n.toNat

def CountedU64.step {n : BitVec 64} (a : CountedU64 n) (hlt : a.i.toNat < n.toNat) :
    CountedU64 n :=
  ⟨a.i + BitVec.ofInt 64 1, bv64_add_one_le hlt⟩

/-- Counted `unsigned long` loop state with a scalar accumulator `acc`. -/
structure CountedAccU64 (n : BitVec 64) (k : IntKind) where
  i : BitVec 64
  acc : BitVec k.bits
  hle : i.toNat ≤ n.toNat

def CountedAccU64.step {n : BitVec 64} {k : IntKind} (a : CountedAccU64 n k)
    (acc' : BitVec k.bits) (hlt : a.i.toNat < n.toNat) : CountedAccU64 n k :=
  ⟨a.i + BitVec.ofInt 64 1, acc', bv64_add_one_le hlt⟩

/-- Counted `unsigned int` loop state: `0 ≤ i ≤ n`. -/
structure CountedU32 (n : BitVec 32) where
  i : BitVec 32
  hle : i.toNat ≤ n.toNat

def CountedU32.step {n : BitVec 32} (a : CountedU32 n) (hlt : a.i.toNat < n.toNat) :
    CountedU32 n :=
  ⟨a.i + BitVec.ofInt 32 1, bv32_add_one_le hlt⟩

/-- Counted `unsigned int` loop state with a scalar accumulator `acc`. -/
structure CountedAccU32 (n : BitVec 32) (k : IntKind) where
  i : BitVec 32
  acc : BitVec k.bits
  hle : i.toNat ≤ n.toNat

def CountedAccU32.step {n : BitVec 32} {k : IntKind} (a : CountedAccU32 n k)
    (acc' : BitVec k.bits) (hlt : a.i.toNat < n.toNat) : CountedAccU32 n k :=
  ⟨a.i + BitVec.ofInt 32 1, acc', bv32_add_one_le hlt⟩

/-- Countdown pointer scan state (`for (; n; n--) ... *s++ ...`):
`q` advances from `o` while `rem` decrements from `n`, preserving `q + rem = o + n`. -/
structure CountdownPtrU64 (o : Int) (n : BitVec 64) where
  rem : BitVec 64
  q : Int
  hlo : o ≤ q
  hsum : q + (rem.toNat : Int) = o + (n.toNat : Int)

def CountdownPtrU64.step {o : Int} {n : BitVec 64} (a : CountdownPtrU64 o n)
    (hpos : 0 < a.rem.toNat) : CountdownPtrU64 o n :=
  ⟨a.rem + BitVec.ofInt 64 (-1), a.q + 1, by have := a.hlo; omega, by
    have hsub := bv64_sub_one_toNat hpos
    have := a.hsum
    omega⟩

/-- NUL-terminated C-string cursor state (`while (*s) s++;`):
`o ≤ q ≤ o + n` inside `CStr tags F b el o n`. -/
structure CstrCursor (o : Int) (n : Nat) where
  q : Int
  hlo : o ≤ q
  hhi : q ≤ o + (n : Int)

def CstrCursor.init (o : Int) (n : Nat) : CstrCursor o n :=
  ⟨o, Int.le_refl o, by omega⟩

def CstrCursor.step {o : Int} {n : Nat} (a : CstrCursor o n) (hlt : a.q < o + (n : Int)) :
    CstrCursor o n :=
  ⟨a.q + 1, by have := a.hlo; omega, by omega⟩

/-- Indexed NUL-terminated C-string scan state (`while (s[i]) i++;`): `i ≤ n`. -/
structure CstrIdxU64 (n : Nat) where
  i : BitVec 64
  hle : i.toNat ≤ n

def CstrIdxU64.step {n : Nat} (a : CstrIdxU64 n) (hlt : a.i.toNat < n)
    (hn64 : n < 2 ^ 64) : CstrIdxU64 n :=
  ⟨a.i + BitVec.ofInt 64 1, by rw [bv64_add_one_toNat (by omega)]; omega⟩

/-- Bounded `unsigned long` prefix-fill state (`for (i = 0; i < n; i++) dst[i] = v;`). -/
structure FillU64 (n : BitVec 64) (v : Val) where
  i : BitVec 64
  vals : Nat → Option Val
  hle : i.toNat ≤ n.toNat
  hfill : PrefixEq vals i.toNat v

def FillU64.step {n : BitVec 64} {v : Val} (a : FillU64 n v) (hlt : a.i.toNat < n.toNat) :
    FillU64 n v :=
  ⟨a.i + BitVec.ofInt 64 1, setAt a.vals a.i.toNat (some v), bv64_add_one_le hlt, by
    rw [bv64_add_one_toNat_of_lt hlt]; exact a.hfill.step⟩

/-- Bounded `unsigned long` prefix-copy / initialization state (`for (i = 0; i < n; i++) dst[i] = src[i];`). -/
structure CopyU64 (n : BitVec 64) where
  i : BitVec 64
  vals : Nat → Option Val
  hle : i.toNat ≤ n.toNat
  hinit : PrefixInit vals i.toNat

def CopyU64.step {n : BitVec 64} (a : CopyU64 n) (x : Val) (hlt : a.i.toNat < n.toNat) :
    CopyU64 n :=
  ⟨a.i + BitVec.ofInt 64 1, setAt a.vals a.i.toNat (some x), bv64_add_one_le hlt, by
    rw [bv64_add_one_toNat_of_lt hlt]; exact a.hinit.step⟩

/-- Bounded `unsigned int` prefix-fill state (`for (i = 0; i < n; i++) dst[i] = v;`). -/
structure FillU32 (n : BitVec 32) (v : Val) where
  i : BitVec 32
  vals : Nat → Option Val
  hle : i.toNat ≤ n.toNat
  hfill : PrefixEq vals i.toNat v

def FillU32.step {n : BitVec 32} {v : Val} (a : FillU32 n v) (hlt : a.i.toNat < n.toNat) :
    FillU32 n v :=
  ⟨a.i + BitVec.ofInt 32 1, setAt a.vals a.i.toNat (some v), bv32_add_one_le hlt, by
    rw [bv32_add_one_toNat_of_lt hlt]; exact a.hfill.step⟩

/-- Bounded `unsigned int` prefix-copy / initialization state. -/
structure CopyU32 (n : BitVec 32) where
  i : BitVec 32
  vals : Nat → Option Val
  hle : i.toNat ≤ n.toNat
  hinit : PrefixInit vals i.toNat

def CopyU32.step {n : BitVec 32} (a : CopyU32 n) (x : Val) (hlt : a.i.toNat < n.toNat) :
    CopyU32 n :=
  ⟨a.i + BitVec.ofInt 32 1, setAt a.vals a.i.toNat (some x), bv32_add_one_le hlt, by
    rw [bv32_add_one_toNat_of_lt hlt]; exact a.hinit.step⟩

/-! ## Additional `SafeN` rules for loop bodies -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

private theorem unqual_idem (ty : CTy) : ty.unqual.unqual = ty.unqual := unqual_idemp ty

/-- Scalar cast between any two integer kinds (`(unsigned long)(p - s)`, `(int)x`, `(unsigned char)v`). -/
theorem castVal_int_any {m : Mem} {ty : CTy} {k1 k2 : IntKind} (bv : BitVec k1.bits)
    (hk2 : ty.unqual.intKind? = some k2) :
    castVal m ty (.int k1 bv) =
      some (.int k2 (BitVec.ofInt k2.bits (if k1.signed then bv.toInt else (bv.toNat : Int)))) := by
  have hnv : ty.unqual.isVoid = false := by
    unfold CTy.intKind? at hk2
    unfold CTy.isVoid
    rw [unqual_idem] at hk2 ⊢
    cases hu : ty.unqual <;> rw [hu] at hk2 <;> simp at hk2 ⊢
  unfold castVal
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, hk2, ofIntCast]

/-- Unsigned 64-bit addition wraps modulo `2^64` with no overflow side condition. -/
theorem applyBinary_u64_add {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {a b : BitVec 64}
    (hty : applyBinary cfg tags m .add (.int .u64 a) t1 (.int .u64 b) t2 =
      evalIntBinary .add (.int .u64 a) (.int .u64 b)) :
    applyBinary cfg tags m .add (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .u64 (a + b), .int .u64) := by
  rw [hty]
  have hua : IntKind.usualArith .u64 .u64 = .u64 := rfl
  unfold evalIntBinary
  simp only [valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ofIntExact, Bool.false_eq_true, ↓reduceIte, pure,
    Option.some.injEq, Prod.mk.injEq, and_true,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine congrArg (Val.int .u64) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofInt, BitVec.toNat_add]
  have hmod : (((a.toNat : Int) + (b.toNat : Int)) % ((2 ^ 64 : Nat) : Int)).toNat =
      (a.toNat + b.toNat) % 2 ^ 64 := by omega
  simpa using hmod

/-- Unsigned 32-bit addition wraps modulo `2^32` with no overflow side condition. -/
theorem applyBinary_u32_add {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {a b : BitVec 32}
    (hty : applyBinary cfg tags m .add (.int .u32 a) t1 (.int .u32 b) t2 =
      evalIntBinary .add (.int .u32 a) (.int .u32 b)) :
    applyBinary cfg tags m .add (.int .u32 a) t1 (.int .u32 b) t2 =
      some (.int .u32 (a + b), .int .u32) := by
  rw [hty]
  have hua : IntKind.usualArith .u32 .u32 = .u32 := rfl
  unfold evalIntBinary
  simp only [valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ofIntExact, Bool.false_eq_true, ↓reduceIte, pure,
    Option.some.injEq, Prod.mk.injEq, and_true,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine congrArg (Val.int .u32) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofInt, BitVec.toNat_add]
  have hmod : (((a.toNat : Int) + (b.toNat : Int)) % ((2 ^ 32 : Nat) : Int)).toNat =
      (a.toNat + b.toNat) % 2 ^ 32 := by omega
  simpa using hmod

/-- Compound assignment `acc += x` on an `unsigned long` slot (no overflow side condition). -/
theorem SafeN.u64_add_assign {n : Nat} {b : BlockId} {ty vty : CTy} {kd : AllocKind}
    {a x : BitVec 64} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hty : applyBinary cfg prog.tags m .add (.int .u64 a) ty (.int .u64 x) vty =
      evalIntBinary .add (.int .u64 a) (.int .u64 x))
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .u64 a))))
    (hsk : scalarKind? ty = some (.int .u64)) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some (.int .u64 (a + x))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 (a + x)) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 x) vty) (.assignRhsF .addEq b 0 ty :: fs)) ctx mods)
        env blks m os k) := by
  have hk_ty : ty.unqual.intKind? = some .u64 := by
    unfold scalarKind? at hsk
    unfold CTy.intKind?
    rw [unqual_idem]
    cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
    · subst hsk; rfl
    · rename_i isU; cases isU <;> simp at hsk
  exact SafeN.assign_op rfl hS hi hsk hnc hmods (applyBinary_u64_add hty)
    (castVal_int_self (k := .u64) (a + x) hk_ty) hk

/-- Compound assignment `acc += x` on an `unsigned int` slot (no overflow side condition). -/
theorem SafeN.u32_add_assign {n : Nat} {b : BlockId} {ty vty : CTy} {kd : AllocKind}
    {a x : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hty : applyBinary cfg prog.tags m .add (.int .u32 a) ty (.int .u32 x) vty =
      evalIntBinary .add (.int .u32 a) (.int .u32 x))
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.int .u32 a))))
    (hsk : scalarKind? ty = some (.int .u32)) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some (.int .u32 (a + x))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u32 (a + x)) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 x) vty) (.assignRhsF .addEq b 0 ty :: fs)) ctx mods)
        env blks m os k) := by
  have hk_ty : ty.unqual.intKind? = some .u32 := by
    unfold scalarKind? at hsk
    unfold CTy.intKind?
    rw [unqual_idem]
    cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
    · subst hsk; rfl
    · rename_i isU; cases isU <;> simp at hsk
      rfl
  exact SafeN.assign_op rfl hS hi hsk hnc hmods (applyBinary_u32_add hty)
    (castVal_int_self (k := .u32) (a + x) hk_ty) hk

/-- General scalar `p[i]` read from a read-only frame array `FArr tags F b ael len`,
handling arbitrary scalar element widths (`i8`, `u8`, `i32`, `u32`, `u64`, pointers, etc.)
and qualifier/typedef differences between `el` and `ael`. -/
theorem SafeN.farr_index {n : Nat} {ity pty el ael : CTy} {b : BlockId} {len : Nat}
    {kk : IntKind} {bv : BitVec kk.bits} {idx : Int} {sk : ScalarKind}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len)
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hsk : scalarKind? el = some sk) (hidx : IntOf kk bv idx)
    (hmods : ModsOwned atoms mods)
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ v, Canon sk v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b 0) pty :: fs))
        ctx mods) env blks m os k) := by
  obtain ⟨blk, hF, hab⟩ := harr.retype hel
  exact SafeN.index_frame_mods hS hF hab hpty hidx.valAsInt hsk hmods hlo hhi hk

/-- Integer-specialized `p[i]` read from `FArr tags F b ael len`: directly introduces the
concrete `BitVec ek.bits` element value without requiring a separate `Canon.int_cases` unpack. -/
theorem SafeN.farr_index_int {n : Nat} {ity pty el ael : CTy} {b : BlockId} {len : Nat}
    {kk ek : IntKind} {bv : BitVec kk.bits} {idx : Int}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len)
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hsk : scalarKind? el = some (.int ek)) (hidx : IntOf kk bv idx)
    (hmods : ModsOwned atoms mods)
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ x : BitVec ek.bits,
      SafeN prog cfg ext n (.running (.expr (.ret (.rval (.int ek x) el.decay) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b 0) pty :: fs))
        ctx mods) env blks m os k) :=
  SafeN.farr_index hS harr hpty hel hsk hidx hmods hlo hhi fun v hcan => by
    obtain ⟨x, rfl⟩ := hcan.int_cases
    exact hk x

end

/-! ## Loop-safe symbolic execution stepper -/

set_option hygiene false in
/-- Prove `ModsOwned atoms mods` automatically for frame reads inside expressions that may
have modified local stack slots (`*s++`, `dst[i] = src[i]`, etc.). -/
macro "c_mods_owned" : tactic => `(tactic| (
  repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
/-- Discharge arithmetic side conditions inside loop bodies (`omega`, `BitVec` counter
identities, `c_side`, and Lean's built-in `grind` fallback). -/
macro "c_loop_arith" : tactic => `(tactic| focus (first
  | omega
  | (simp only [bv64_zero_toNat, bv32_zero_toNat, IntKind.bits, Int.ofNat_eq_natCast] at *;
     first | done | omega)
  | (have _ := bv64_add_one_toNat (a := _) (by omega); omega)
  | (have _ := bv64_sub_one_toNat (a := _) (by omega); omega)
  | (have _ := bv32_add_one_toNat (a := _) (by omega); omega)
  | (have _ := bv32_sub_one_toNat (a := _) (by omega); omega)
  | c_side
  | ((try simp only [bv64_zero_toNat, bv32_zero_toNat, IntKind.bits] at *);
     (try simp only [bmod_256, bmod_65536, bmod_4294967296, bmod_18446744073709551616] at *);
     first | omega | grind)))

set_option hygiene false in
/-- Loop-body extensions to `c_step_core`:
- general scalar `FArr` indexing (`SafeN.farr_index_int`, `SafeN.farr_index`),
- unsigned `+=` (`SafeN.u64_add_assign`, `SafeN.u32_add_assign`),
- pointer/integer casts via `c_cast_auto` and `castVal_int_any`,
- `SafeN.assign` / `SafeN.return_val` with `c_cast_auto`,
- `SafeN.u64_add` / `SafeN.u32_add` binary operators,
- `SafeN.arr_assign` with `c_cast_auto`. -/
macro "c_loop_step_ext" : tactic => `(tactic| first
  | (apply SafeN.farr_index_int (hS := hS); assumption; rfl; rfl; rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_mods_owned;
     c_loop_arith; c_loop_arith; intro _x_farr)
  | (apply SafeN.farr_index (hS := hS); assumption; rfl; rfl; rfl;
     (first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩); c_mods_owned;
     c_loop_arith; c_loop_arith; intro _v_farr _hc_farr)
  | (apply SafeN.u64_add_assign (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; c_nomods;
     clear hS; intro _ hS)
  | (apply SafeN.u32_add_assign (hS := hS); (with_reducible rfl); c_nth; rfl; rfl; c_nomods;
     clear hS; intro _ hS)
  | (apply SafeN.binop (hop := applyBinary_u64_add (by with_reducible rfl)))
  | (apply SafeN.binop (hop := applyBinary_u32_add (by with_reducible rfl)))
  | (apply SafeN.cast; first | c_cast_auto | exact castVal_int_any _ rfl)
  | (apply SafeN.arr_assign (hS := hS); c_nth; rfl; rfl; rfl; c_nomods_arr;
     c_loop_arith; c_loop_arith; rfl; (first | c_cast_auto | exact castVal_int_any _ rfl);
     clear hS; intro _ hS)
  | (apply SafeN.assign (hS := hS); c_nth; rfl; rfl; c_nomods;
     (first | c_cast_auto | exact castVal_int_any _ rfl); clear hS; intro _ hS)
  | (apply SafeN.return_val (hS := hS); rfl; rfl;
     (first | c_cast_auto | exact castVal_int_any _ rfl); c_pop; clear hS; intro _ hS)
  | (apply SafeN.decl_some (hd := stepDet_varInit ..) (hS := hS); rfl;
     (intro _; first | c_cast_auto | exact castVal_int_any _ rfl); clear hS; intro _ hS))

set_option hygiene false in
/-- One step of loop-safe symbolic execution (always halts at loop heads and open join points).
Tries `SafeN.arr_assign` with `c_cast_auto` ahead of `c_step_core` so typed scalar writes
(`dst[i] = v`) preserve symbolic values via `castVal_int_self` rather than expanding `ofIntCast`. -/
macro "c_loop_step" : tactic => `(tactic| (
  c_fail_at_loop_head
  c_fail_at_join
  (first
    | (apply SafeN.arr_assign (hS := hS); c_nth; rfl; rfl; rfl; c_nomods_arr;
       c_loop_arith; c_loop_arith; rfl; c_cast_auto; clear hS; intro _ hS)
    | c_step_core
    | c_loop_step_ext) <;> (c_val; c_forget_big; c_norm_atoms)))

set_option hygiene false in
/-- Advance all open subgoals with loop-safe symbolic execution until every subgoal is at a
loop head, back-edge, or function exit. -/
macro "c_loop_steps" : tactic => `(tactic| repeat (any_goals c_loop_step))

/-! ## Loop-exit and back-edge closers -/

set_option hygiene false in
/-- Close a function exit after a loop (handles `RetCanon`, `PrefixEq`, `PrefixInit`,
`arr` with existential final contents, and all `c_struct_exit` shapes). -/
macro "c_loop_exit" : tactic => `(tactic| (
  first
    | c_struct_exit
    | (try dsimp only [paramSlotsC, removeAt, replaceAt] at *
       try simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
       refine body_exit hk hS (fun h' howned => ?_)
       c_whnf_goal
       first
         | exact ⟨rfl, _, sepList_singleton_elim howned⟩
         | exact ⟨rfl, _, sepList_singleton_elim howned, by
             first
               | exact PrefixEq.of_eq (by assumption) (by omega)
               | exact PrefixInit.of_eq (by assumption) (by omega)
               | (have _heq_exit : _ = _ := by omega; simpa [_heq_exit] using (by assumption))⟩
         | exact ⟨_, sepList_singleton_elim howned, by
             first
               | exact PrefixEq.of_eq (by assumption) (by omega)
               | exact PrefixInit.of_eq (by assumption) (by omega)⟩
         | exact ⟨_, sepList_singleton_elim howned⟩
         | (refine ⟨?_, ?_⟩
            · c_post_pure
            · first
                | exact sepList_singleton_elim howned
                | exact ⟨_, sepList_singleton_elim howned⟩
                | exact ⟨_, sepList_singleton_elim howned, by
                    first
                      | exact PrefixEq.of_eq (by assumption) (by omega)
                      | exact PrefixInit.of_eq (by assumption) (by omega)⟩))))

/-! ## Automatic loop-invariant synthesis from the live symbolic heap -/

section InvariantSynth

open Lean Elab Tactic Meta

/-- Decompose a concrete list expression `[a₀, a₁, …]` (in WHNF spine) into an array of elements. -/
private def unpackAtomList (e : Expr) : MetaM (Option (Array Expr)) := do
  let mut cur := e
  let mut out : Array Expr := #[]
  for _ in [:64] do
    let w ← whnf cur
    if w.isAppOfArity ``List.nil 1 then
      return some out
    if w.isAppOfArity ``List.cons 3 then
      out := out.push w.getAppArgs[1]!
      cur := w.getAppArgs[2]!
    else
      return none
  return none

/-- Rebuild a `List HProp` expression from an array of `HProp` expressions. -/
private def packAtomList (atoms : Array Expr) : MetaM Expr := do
  let hprop := mkConst ``C99.Logic.HProp
  let mut res := mkApp (mkConst ``List.nil [.zero]) hprop
  for a in atoms.reverse do
    res := mkApp3 (mkConst ``List.cons [.zero]) hprop a res
  return res

/-- Extract the atom array from `hS : St m atoms F` in the current local context. -/
private def getStateAtoms : TacticM (Array Expr) := withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hS
    | throwError "AutoLoop: no symbolic-state hypothesis `hS` in context"
  let ty ← instantiateMVars decl.type
  unless ty.isAppOfArity ``C99.Logic.St 3 do
    throwError "AutoLoop: `hS` is not a `St m atoms F` hypothesis"
  let some atoms ← unpackAtomList ty.getAppArgs[1]!
    | throwError "AutoLoop: `hS` atom list is not a concrete list"
  return atoms

/-- Check whether `e` is `slot tags kd b ty (some val)` and return `(tags, kd, b, ty, val)`. -/
private def matchSlotSome? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``C99.Logic.slot 5 then
    let args := e.getAppArgs
    let ov ← whnf args[4]!
    if ov.isAppOfArity ``Option.some 2 then
      return some (args[0]!, args[1]!, args[2]!, args[3]!, ov.getAppArgs[1]!)
  return none

/-- Build `slot tags kd b ty (some val)`. -/
private def mkSlotSome (tags kd b ty val : Expr) : Expr :=
  let optVal := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Machine.Val) val
  mkAppN (mkConst ``C99.Logic.slot) #[tags, kd, b, ty, optVal]

/-- Check whether `e` is `arr tags kd b el len vals` and return `(tags, kd, b, el, len, vals)`. -/
private def matchArr? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``C99.Logic.arr 6 then
    let a := e.getAppArgs
    return some (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  return none

/-- Build `arr tags kd b el len vals`. -/
private def mkArr (tags kd b el len vals : Expr) : Expr :=
  mkAppN (mkConst ``C99.Logic.arr) #[tags, kd, b, el, len, vals]

/-- Check whether a `Val` expression is `.int k bv`, returning `(k, bv)`. -/
private def matchValInt? (v : Expr) : MetaM (Option (Expr × Expr)) := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``Machine.Val.int 2 then
    return some (v.getAppArgs[0]!, v.getAppArgs[1]!)
  return none

private structure LoopPtr where
  block : Expr
  offset : Expr
  origin : Expr
  deriving Inhabited

/-- A cursor advances within the same allocation or subobject. -/
private def LoopPtr.atOffset (p : LoopPtr) (offset : Expr) : Expr :=
  mkApp3 (mkConst ``Machine.Val.ptr) p.block offset p.origin

private def matchValPtr? (v : Expr) : MetaM (Option LoopPtr) := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``Machine.Val.ptr 3 then
    let args := v.getAppArgs
    return some ⟨args[0]!, args[1]!, args[2]!⟩
  return none

/-- Test if `bv` is definitionally zero of width `w` (`0#64` or `0#32`). -/
private def isZeroBV (w : Nat) (bv : Expr) : MetaM Bool := do
  let z ← mkAppM ``BitVec.ofNat #[mkNatLit w, mkNatLit 0]
  withoutModifyingState (isDefEq bv z)

/-- Find the first `FArr tags F b ael len` hypothesis in the local context, returning `(b, len)`. -/
private def findFArrHyp : TacticM (Option (Expr × Expr × Expr)) := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOfArity ``C99.Logic.FArr 5 then
      let a := ty.getAppArgs
      return some (decl.toExpr, a[2]!, a[4]!)
  return none

/-- Find the first `CStr tags F b el o n` hypothesis in the local context, returning `(h, b, o, n)`. -/
private def findCStrHyp : TacticM (Option (Expr × Expr × Expr × Expr)) := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOfArity ``C99.Logic.CStr 6 then
      let a := ty.getAppArgs
      return some (decl.toExpr, a[2]!, a[4]!, a[5]!)
  return none

/-- Extract the integer offset `o : Int` from a pointer offset `off : Int64` (handles both
`0 : Int64` and `Int64.ofInt o`). -/
private def extractPtrOffset (off : Expr) : MetaM (Option Expr) := do
  let off ← instantiateMVars off
  if off.isAppOfArity ``Int64.ofInt 1 then
    return some off.getAppArgs[0]!
  let z64 ← mkAppM ``Int64.ofInt #[mkIntLit 0]
  if ← withoutModifyingState (isDefEq off z64) then
    return some (mkIntLit 0)
  return none

/-- Apply `c_loop` with synthesized invariant `I : α → List HProp` and initial state `a0 : α`. -/
private def applySynthesizedLoop (IExpr a0Expr : Expr) : TacticM Unit := do
  let ISyn ← Term.exprToSyntax IExpr
  let a0Syn ← Term.exprToSyntax a0Expr
  evalTactic (← `(tactic| c_loop ($ISyn) ($a0Syn)))

set_option hygiene false in
/-- Synthesize and apply a `CstrCursor` or `CstrIdxU64` invariant at a C-string loop head
from the current symbolic heap `hS` and `CStr` frame hypothesis. -/
elab "c_synth_cstr_loop" : tactic => withMainContext do
  let some (_, bStr, oStr, nStr) ← findCStrHyp
    | throwError "c_synth_cstr_loop: no `CStr` hypothesis in context"
  let atoms ← getStateAtoms
  -- Pattern 1: advancing pointer slot `.ptr bStr (Int64.ofInt oStr)`
  let mut ptrIdx : Option (Nat × Expr × Expr × Expr × Expr × LoopPtr) := none
  for idx in [:atoms.size] do
    if let some (tags, kd, bSlot, tySlot, val) ← matchSlotSome? atoms[idx]! then
      if let some p ← matchValPtr? val then
        if ← withoutModifyingState (isDefEq p.block bStr) then
          let targetOff ← mkAppM ``Int64.ofInt #[oStr]
          if ← withoutModifyingState (isDefEq p.offset targetOff) then
            ptrIdx := some (idx, tags, kd, bSlot, tySlot, p)
            break
  if let some (pIdx, tags, kd, bSlot, tySlot, p) := ptrIdx then
    let stTy := mkApp2 (mkConst ``C99.Logic.CstrCursor) oStr nStr
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let qExpr := mkApp3 (mkConst ``C99.Logic.CstrCursor.q) oStr nStr a
      let offExpr := mkApp (mkConst ``Int64.ofInt) qExpr
      let ptrVal := p.atOffset offExpr
      let newSlot := mkSlotSome tags kd bSlot tySlot ptrVal
      let newAtoms := atoms.set! pIdx newSlot
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let a0Expr := mkApp2 (mkConst ``C99.Logic.CstrCursor.init) oStr nStr
    applySynthesizedLoop IExpr a0Expr
    return
  -- Pattern 2: indexed `size_t i = 0; while (s[i]) i++;`
  let mut cntIdx : Option (Nat × Expr × Expr × Expr × Expr) := none
  for idx in [:atoms.size] do
    if let some (tags, kd, bSlot, tySlot, val) ← matchSlotSome? atoms[idx]! then
      if let some (k, bv) ← matchValInt? val then
        if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u64)) then
          if ← isZeroBV 64 bv then
            cntIdx := some (idx, tags, kd, bSlot, tySlot)
            break
  if let some (cIdx, tags, kd, bSlot, tySlot) := cntIdx then
    let stTy := mkApp (mkConst ``C99.Logic.CstrIdxU64) nStr
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let iExpr := mkApp2 (mkConst ``C99.Logic.CstrIdxU64.i) nStr a
      let intVal := mkApp2 (mkConst ``Machine.Val.int) (mkConst ``Machine.IntKind.u64) iExpr
      let newSlot := mkSlotSome tags kd bSlot tySlot intVal
      let newAtoms := atoms.set! cIdx newSlot
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let z64 ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0]
    let a0Expr ← mkAppM ``C99.Logic.CstrIdxU64.mk #[z64, ← mkAppM ``Nat.zero_le #[nStr]]
    applySynthesizedLoop IExpr a0Expr
    return
  throwError "c_synth_cstr_loop: could not locate C-string cursor or index slot in `hS`"

set_option hygiene false in
/-- Synthesize and apply a `CountedU64` / `CountedAccU64` / `CountedU32` / `CountedAccU32` /
`CountdownPtrU64` invariant at a counted scan loop head from `hS` and `FArr`. -/
elab "c_synth_counted_loop" : tactic => withMainContext do
  let atoms ← getStateAtoms
  let farr? ← findFArrHyp
  -- First, inspect all integer slots and pointer slots in `atoms`
  let mut zeroU64 : Array (Nat × Expr × Expr × Expr × Expr) := #[]
  let mut zeroU32 : Array (Nat × Expr × Expr × Expr × Expr) := #[]
  let mut nonZeroU64 : Array (Nat × Expr × Expr × Expr × Expr × Expr) := #[]
  let mut nonZeroU32 : Array (Nat × Expr × Expr × Expr × Expr × Expr) := #[]
  let mut ptrSlots : Array (Nat × Expr × Expr × Expr × Expr × LoopPtr × Expr) := #[]
  for idx in [:atoms.size] do
    if let some (tags, kd, bSlot, tySlot, val) ← matchSlotSome? atoms[idx]! then
      if let some (k, bv) ← matchValInt? val then
        if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u64)) then
          if ← isZeroBV 64 bv then
            zeroU64 := zeroU64.push (idx, tags, kd, bSlot, tySlot)
          else
            nonZeroU64 := nonZeroU64.push (idx, tags, kd, bSlot, tySlot, bv)
        else if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u32)) then
          if ← isZeroBV 32 bv then
            zeroU32 := zeroU32.push (idx, tags, kd, bSlot, tySlot)
          else
            nonZeroU32 := nonZeroU32.push (idx, tags, kd, bSlot, tySlot, bv)
      else if let some p ← matchValPtr? val then
        if let some oInt ← extractPtrOffset p.offset then
          ptrSlots := ptrSlots.push (idx, tags, kd, bSlot, tySlot, p, oInt)

  -- Pattern A: Indexed `u64` loop (`i = 0`, upper bound `n : BitVec 64`, optional `acc`)
  if zeroU64.size ≥ 1 && nonZeroU64.size ≥ 1 then
    let (_, _, _, _, _, nBV) := nonZeroU64[0]!
    if zeroU64.size ≥ 2 then
      -- First zero slot in `atoms` is usually the later-declared local `i`; second is `acc`
      -- (or vice versa; we generalize BOTH with `CountedAccU64`!)
      let (iIdx, iTags, iKd, iB, iTy) := zeroU64[0]!
      let (aIdx, aTags, aKd, aB, aTy) := zeroU64[1]!
      let u64K := mkConst ``Machine.IntKind.u64
      let stTy := mkApp2 (mkConst ``C99.Logic.CountedAccU64) nBV u64K
      let IExpr ← withLocalDeclD `a stTy fun a => do
        let iExpr := mkApp3 (mkConst ``C99.Logic.CountedAccU64.i) nBV u64K a
        let accExpr := mkApp3 (mkConst ``C99.Logic.CountedAccU64.acc) nBV u64K a
        let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u64K iExpr)
        let newA := mkSlotSome aTags aKd aB aTy (mkApp2 (mkConst ``Machine.Val.int) u64K accExpr)
        let newAtoms := (atoms.set! iIdx newI).set! aIdx newA
        mkLambdaFVars #[a] (← packAtomList newAtoms)
      let z64 ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0]
      let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
      let a0Expr := mkAppN (mkConst ``C99.Logic.CountedAccU64.mk) #[nBV, u64K, z64, z64, hle]
      applySynthesizedLoop IExpr a0Expr
      return
    else
      let (iIdx, iTags, iKd, iB, iTy) := zeroU64[0]!
      let u64K := mkConst ``Machine.IntKind.u64
      let stTy := mkApp (mkConst ``C99.Logic.CountedU64) nBV
      let IExpr ← withLocalDeclD `a stTy fun a => do
        let iExpr := mkApp2 (mkConst ``C99.Logic.CountedU64.i) nBV a
        let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u64K iExpr)
        let newAtoms := atoms.set! iIdx newI
        mkLambdaFVars #[a] (← packAtomList newAtoms)
      let z64 ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0]
      let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
      let a0Expr := mkAppN (mkConst ``C99.Logic.CountedU64.mk) #[nBV, z64, hle]
      applySynthesizedLoop IExpr a0Expr
      return

  -- Pattern B: Countdown `u64` + advancing pointer (`for (; n; n--) ... *s++ ...`)
  if nonZeroU64.size ≥ 1 && ptrSlots.size ≥ 1 then
    let (nIdx, nTags, nKd, nB, nTy, nBV) := nonZeroU64[0]!
    let mut chosenPtr := ptrSlots[0]!
    if let some (_, bFarr, _) := farr? then
      for p in ptrSlots do
        let (_, _, _, _, _, ptr, _) := p
        if ← withoutModifyingState (isDefEq ptr.block bFarr) then
          chosenPtr := p
          break
    let (pIdx, pTags, pKd, pB, pTy, ptr, oInt) := chosenPtr
    let u64K := mkConst ``Machine.IntKind.u64
    let stTy := mkApp2 (mkConst ``C99.Logic.CountdownPtrU64) oInt nBV
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let remExpr := mkApp3 (mkConst ``C99.Logic.CountdownPtrU64.rem) oInt nBV a
      let qExpr := mkApp3 (mkConst ``C99.Logic.CountdownPtrU64.q) oInt nBV a
      let newN := mkSlotSome nTags nKd nB nTy (mkApp2 (mkConst ``Machine.Val.int) u64K remExpr)
      let newP := mkSlotSome pTags pKd pB pTy
        (ptr.atOffset (mkApp (mkConst ``Int64.ofInt) qExpr))
      let newAtoms := (atoms.set! nIdx newN).set! pIdx newP
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let hlo ← mkAppM ``Int.le_refl #[oInt]
    let nNat ← mkAppM ``BitVec.toNat #[nBV]
    let nInt := mkApp (mkConst ``Int.ofNat) nNat
    let hsum ← mkAppM ``Eq.refl #[← mkAppM ``HAdd.hAdd #[oInt, nInt]]
    let a0Expr := mkAppN (mkConst ``C99.Logic.CountdownPtrU64.mk) #[oInt, nBV, nBV, oInt, hlo, hsum]
    applySynthesizedLoop IExpr a0Expr
    return

  -- Pattern C: Indexed `u32` loop
  if zeroU32.size ≥ 1 && nonZeroU32.size ≥ 1 then
    let (_, _, _, _, _, nBV) := nonZeroU32[0]!
    let u32K := mkConst ``Machine.IntKind.u32
    if zeroU32.size ≥ 2 then
      let (iIdx, iTags, iKd, iB, iTy) := zeroU32[0]!
      let (aIdx, aTags, aKd, aB, aTy) := zeroU32[1]!
      let stTy := mkApp2 (mkConst ``C99.Logic.CountedAccU32) nBV u32K
      let IExpr ← withLocalDeclD `a stTy fun a => do
        let iExpr := mkApp3 (mkConst ``C99.Logic.CountedAccU32.i) nBV u32K a
        let accExpr := mkApp3 (mkConst ``C99.Logic.CountedAccU32.acc) nBV u32K a
        let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u32K iExpr)
        let newA := mkSlotSome aTags aKd aB aTy (mkApp2 (mkConst ``Machine.Val.int) u32K accExpr)
        let newAtoms := (atoms.set! iIdx newI).set! aIdx newA
        mkLambdaFVars #[a] (← packAtomList newAtoms)
      let z32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
      let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
      let a0Expr := mkAppN (mkConst ``C99.Logic.CountedAccU32.mk) #[nBV, u32K, z32, z32, hle]
      applySynthesizedLoop IExpr a0Expr
      return
    else
      let (iIdx, iTags, iKd, iB, iTy) := zeroU32[0]!
      let stTy := mkApp (mkConst ``C99.Logic.CountedU32) nBV
      let IExpr ← withLocalDeclD `a stTy fun a => do
        let iExpr := mkApp2 (mkConst ``C99.Logic.CountedU32.i) nBV a
        let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u32K iExpr)
        let newAtoms := atoms.set! iIdx newI
        mkLambdaFVars #[a] (← packAtomList newAtoms)
      let z32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
      let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
      let a0Expr := mkAppN (mkConst ``C99.Logic.CountedU32.mk) #[nBV, z32, hle]
      applySynthesizedLoop IExpr a0Expr
      return

  throwError "c_synth_counted_loop: could not match counted index or countdown pointer loop in `hS`"

set_option hygiene false in
/-- Synthesize and apply a `FillU64` / `FillU32` invariant at a bounded buffer-fill loop head
from the owned `arr` atom, loop index slot, bound slot, and fill-value slot in `hS`. -/
elab "c_synth_fill_loop" : tactic => withMainContext do
  let atoms ← getStateAtoms
  let mut arrInfo : Option (Nat × Expr × Expr × Expr × Expr × Expr × Expr) := none
  let mut zeroU64 : Option (Nat × Expr × Expr × Expr × Expr) := none
  let mut zeroU32 : Option (Nat × Expr × Expr × Expr × Expr) := none
  let mut boundU64 : Option Expr := none
  let mut boundU32 : Option Expr := none
  let mut fillVal : Option Expr := none
  for idx in [:atoms.size] do
    if let some (tags, kd, bArr, elArr, lenArr, valsArr) ← matchArr? atoms[idx]! then
      arrInfo := some (idx, tags, kd, bArr, elArr, lenArr, valsArr)
    else if let some (tags, kd, bSlot, tySlot, val) ← matchSlotSome? atoms[idx]! then
      if let some (k, bv) ← matchValInt? val then
        if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u64)) then
          if ← isZeroBV 64 bv then
            if zeroU64.isNone then zeroU64 := some (idx, tags, kd, bSlot, tySlot)
          else
            if boundU64.isNone then boundU64 := some bv
        else if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u32)) then
          if ← isZeroBV 32 bv then
            if zeroU32.isNone then zeroU32 := some (idx, tags, kd, bSlot, tySlot)
          else
            if boundU32.isNone then boundU32 := some bv
        else
          -- e.g. `u8`, `i8`, `i32` fill value parameter
          if fillVal.isNone then fillVal := some val
  let some (aIdx, aTags, aKd, bArr, elArr, lenArr, vals0) := arrInfo
    | throwError "c_synth_fill_loop: no owned `arr` atom in `hS`"
  -- If fill value wasn't a non-u64/u32 integer, check if there's a second non-zero u64/u32 slot
  let vExpr ← match fillVal with
    | some v => pure v
    | none =>
      let mut found : Option Expr := none
      for idx in [:atoms.size] do
        if let some (_, _, _, tySlot, val) ← matchSlotSome? atoms[idx]! then
          if ← withoutModifyingState (isDefEq tySlot elArr) then
            found := some val
            break
      match found with
      | some v => pure v
      | none => throwError "c_synth_fill_loop: could not locate fill-value slot in `hS`"
  if let (some (iIdx, iTags, iKd, iB, iTy), some nBV) := (zeroU64, boundU64) then
    let u64K := mkConst ``Machine.IntKind.u64
    let stTy := mkApp2 (mkConst ``C99.Logic.FillU64) nBV vExpr
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let iExpr := mkApp3 (mkConst ``C99.Logic.FillU64.i) nBV vExpr a
      let valsExpr := mkApp3 (mkConst ``C99.Logic.FillU64.vals) nBV vExpr a
      let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u64K iExpr)
      let newArr := mkArr aTags aKd bArr elArr lenArr valsExpr
      let newAtoms := (atoms.set! iIdx newI).set! aIdx newArr
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let z64 ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0]
    let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
    let hfill := mkApp2 (mkConst ``C99.Logic.PrefixEq.zero) vals0 vExpr
    let a0Expr := mkAppN (mkConst ``C99.Logic.FillU64.mk) #[nBV, vExpr, z64, vals0, hle, hfill]
    applySynthesizedLoop IExpr a0Expr
    return
  if let (some (iIdx, iTags, iKd, iB, iTy), some nBV) := (zeroU32, boundU32) then
    let u32K := mkConst ``Machine.IntKind.u32
    let stTy := mkApp2 (mkConst ``C99.Logic.FillU32) nBV vExpr
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let iExpr := mkApp3 (mkConst ``C99.Logic.FillU32.i) nBV vExpr a
      let valsExpr := mkApp3 (mkConst ``C99.Logic.FillU32.vals) nBV vExpr a
      let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u32K iExpr)
      let newArr := mkArr aTags aKd bArr elArr lenArr valsExpr
      let newAtoms := (atoms.set! iIdx newI).set! aIdx newArr
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let z32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
    let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
    let hfill := mkApp2 (mkConst ``C99.Logic.PrefixEq.zero) vals0 vExpr
    let a0Expr := mkAppN (mkConst ``C99.Logic.FillU32.mk) #[nBV, vExpr, z32, vals0, hle, hfill]
    applySynthesizedLoop IExpr a0Expr
    return
  throwError "c_synth_fill_loop: could not locate loop index and bound slots in `hS`"

set_option hygiene false in
/-- Synthesize and apply a `CopyU64` / `CopyU32` invariant at a bounded buffer-copy loop head
from the owned destination `arr` atom, loop index slot, and bound slot in `hS`. -/
elab "c_synth_copy_loop" : tactic => withMainContext do
  let atoms ← getStateAtoms
  let mut arrInfo : Option (Nat × Expr × Expr × Expr × Expr × Expr × Expr) := none
  let mut zeroU64 : Option (Nat × Expr × Expr × Expr × Expr) := none
  let mut zeroU32 : Option (Nat × Expr × Expr × Expr × Expr) := none
  let mut boundU64 : Option Expr := none
  let mut boundU32 : Option Expr := none
  for idx in [:atoms.size] do
    if let some (tags, kd, bArr, elArr, lenArr, valsArr) ← matchArr? atoms[idx]! then
      arrInfo := some (idx, tags, kd, bArr, elArr, lenArr, valsArr)
    else if let some (tags, kd, bSlot, tySlot, val) ← matchSlotSome? atoms[idx]! then
      if let some (k, bv) ← matchValInt? val then
        if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u64)) then
          if ← isZeroBV 64 bv then
            if zeroU64.isNone then zeroU64 := some (idx, tags, kd, bSlot, tySlot)
          else
            if boundU64.isNone then boundU64 := some bv
        else if ← withoutModifyingState (isDefEq k (mkConst ``Machine.IntKind.u32)) then
          if ← isZeroBV 32 bv then
            if zeroU32.isNone then zeroU32 := some (idx, tags, kd, bSlot, tySlot)
          else
            if boundU32.isNone then boundU32 := some bv
  let some (aIdx, aTags, aKd, bArr, elArr, lenArr, vals0) := arrInfo
    | throwError "c_synth_copy_loop: no owned destination `arr` atom in `hS`"
  if let (some (iIdx, iTags, iKd, iB, iTy), some nBV) := (zeroU64, boundU64) then
    let u64K := mkConst ``Machine.IntKind.u64
    let stTy := mkApp (mkConst ``C99.Logic.CopyU64) nBV
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let iExpr := mkApp2 (mkConst ``C99.Logic.CopyU64.i) nBV a
      let valsExpr := mkApp2 (mkConst ``C99.Logic.CopyU64.vals) nBV a
      let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u64K iExpr)
      let newArr := mkArr aTags aKd bArr elArr lenArr valsExpr
      let newAtoms := (atoms.set! iIdx newI).set! aIdx newArr
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let z64 ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0]
    let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
    let hinit := mkApp (mkConst ``C99.Logic.PrefixInit.zero) vals0
    let a0Expr := mkAppN (mkConst ``C99.Logic.CopyU64.mk) #[nBV, z64, vals0, hle, hinit]
    applySynthesizedLoop IExpr a0Expr
    return
  if let (some (iIdx, iTags, iKd, iB, iTy), some nBV) := (zeroU32, boundU32) then
    let u32K := mkConst ``Machine.IntKind.u32
    let stTy := mkApp (mkConst ``C99.Logic.CopyU32) nBV
    let IExpr ← withLocalDeclD `a stTy fun a => do
      let iExpr := mkApp2 (mkConst ``C99.Logic.CopyU32.i) nBV a
      let valsExpr := mkApp2 (mkConst ``C99.Logic.CopyU32.vals) nBV a
      let newI := mkSlotSome iTags iKd iB iTy (mkApp2 (mkConst ``Machine.Val.int) u32K iExpr)
      let newArr := mkArr aTags aKd bArr elArr lenArr valsExpr
      let newAtoms := (atoms.set! iIdx newI).set! aIdx newArr
      mkLambdaFVars #[a] (← packAtomList newAtoms)
    let z32 ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit 0]
    let hle ← mkAppM ``Nat.zero_le #[← mkAppM ``BitVec.toNat #[nBV]]
    let hinit := mkApp (mkConst ``C99.Logic.PrefixInit.zero) vals0
    let a0Expr := mkAppN (mkConst ``C99.Logic.CopyU32.mk) #[nBV, z32, vals0, hle, hinit]
    applySynthesizedLoop IExpr a0Expr
    return
  throwError "c_synth_copy_loop: could not locate loop index and bound slots in `hS`"

/-- Unfold `hro : S.ro g args F` down to its representation predicate (`CStr`, `FArr`, `FStr`,
`FObj`, `FVal`, etc.) without unfolding the representation predicate itself into raw `And`/`Exists`. -/
elab "c_unfold_ro" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hro | return
  let mut ty ← instantiateMVars decl.type
  for _ in [:16] do
    let ty' ← whnfCore ty
    if ty'.isAppOf ``C99.Logic.CStr || ty'.isAppOf ``C99.Logic.FArr ||
       ty'.isAppOf ``C99.Logic.FStr || ty'.isAppOf ``C99.Logic.FObj ||
       ty'.isAppOf ``C99.Logic.FVal || ty'.isAppOf ``And ||
       ty'.isConstOf ``True then
      ty := ty'
      break
    match ← unfoldDefinition? ty' with
    | some u => ty := u
    | none =>
      ty := ty'
      break
  if ty != decl.type then
    let g ← getMainGoal
    let g' ← g.changeLocalDecl decl.fvarId ty
    replaceMainGoal [g']

end InvariantSynth

/-! ## Back-edge closer and Class 3 compound tactics -/

set_option hygiene false in
/-- Close a loop back-edge by applying the step-indexed induction hypothesis `ih` with the
updated loop-state structure via its `.step` transition method, discharging arithmetic and
prefix invariants automatically. -/
macro "c_loop_back" : tactic => `(tactic| first
  | exact ih (a.step (by omega)) _ _ hS
  | exact ih (a.step _ (by omega)) _ _ hS
  | exact ih (a.step (by omega) (by omega)) _ _ hS)

set_option hygiene false in
/-- Helper: enter a loop function body with empty or singleton owned heap, exposing `hro`'s
representation predicate (`CStr` / `FArr`) without unfolding it. -/
macro "c_loop_enter" : tactic => `(tactic| (
  c_intro
  c_whnf_hyp hpre
  c_unfold_ro
  first
    | (have ⟨hargs_eq, hl⟩ := hpre
       try (subst hargs_eq)
       try c_unpack_coerced
       c_whnf_hyp hl
       c_body_enter_hl)
    | (have hl : sepList [] h := hpre
       try c_unpack_coerced
       c_body_enter_hl)))

set_option hygiene false in
/-- Close all subgoals after executing a loop body: each subgoal is either a back-edge (`c_loop_back`)
or a function return exit (`c_loop_exit`). -/
macro "c_loop_finish" : tactic => `(tactic| (
  all_goals (first | c_loop_back | c_loop_exit)))

set_option hygiene false in
/-- Prove a Class 3 counted read-only array/byte scan (`for (size_t i = 0; i < n; i++) ...`
or `for (; n; n--) ... *s++ ...`) with automatic invariant synthesis. -/
macro "c_loop_counted_scan" : tactic => `(tactic| (
  c_loop_enter
  c_loop_steps
  c_synth_counted_loop
  try (have _hlo_a := a.hlo; have _hsum_a := a.hsum)
  try (have _hle_a := a.hle)
  c_loop_steps
  c_loop_finish))

set_option hygiene false in
/-- Prove a Class 3 NUL-terminated C-string scan (`while (*s) s++;`, `strlen`-style cursor
difference, `str_is_ascii`-style predicate, or indexed `while (s[i]) i++;`) with automatic
`CStr.farr` extraction and invariant synthesis. -/
macro "c_loop_cstr_scan" : tactic => `(tactic| (
  c_loop_enter
  try (obtain ⟨_L_cstr, _hL_cstr, _hfarr_cstr⟩ := CStr.farr (by assumption))
  try (have _hnonneg_cstr := CStr.nonneg (by assumption))
  try (have _hbound_cstr := (CStr.fstr (by assumption)).bound)
  c_loop_steps
  c_synth_cstr_loop
  try (have _hlo_a := a.hlo; have _hhi_a := a.hhi)
  try (have _hle_a := a.hle)
  c_loop_steps
  c_loop_finish))

set_option hygiene false in
/-- Prove a Class 3 bounded prefix fill (`for (size_t i = 0; i < n; i++) dst[i] = v;`),
automatically synthesizing `FillU64` / `FillU32` and discharging both memory safety and
`PrefixEq` postconditions. -/
macro "c_loop_buf_fill" : tactic => `(tactic| (
  c_loop_enter
  c_loop_steps
  c_synth_fill_loop
  have _hle_a := a.hle
  have _hfill_a := a.hfill
  c_loop_steps
  c_loop_finish))

set_option hygiene false in
/-- Prove a Class 3 bounded prefix copy (`for (size_t i = 0; i < n; i++) dst[i] = src[i];`),
automatically synthesizing `CopyU64` / `CopyU32` and discharging both memory safety and
`PrefixInit` postconditions. -/
macro "c_loop_buf_copy" : tactic => `(tactic| (
  c_loop_enter
  c_loop_steps
  c_synth_copy_loop
  have _hle_a := a.hle
  have _hinit_a := a.hinit
  c_loop_steps
  c_loop_finish))

set_option hygiene false in
/-- Unified Class 3 single-loop compound prover: tries C-string scan, bounded buffer copy,
bounded buffer fill, and counted array/byte scan in order. -/
macro "c_loop_scan" : tactic => `(tactic| first
  | c_loop_cstr_scan
  | c_loop_buf_copy
  | c_loop_buf_fill
  | c_loop_counted_scan)

/-! ## Self-Contained Verification Tests (Class 3 Single-Loop Patterns) -/

section SelfTests

open Lean Elab Term in
local elab "loop_cursor_at% " p:term:max offset:term:max : term => do
  let ptr ← elabTermEnsuringType p (mkConst ``Val)
  let some cursor ← matchValPtr? ptr | throwError "expected a pointer cursor"
  return cursor.atOffset (← elabTermEnsuringType offset (mkConst ``Int64))

/-- Moving a symbolic cursor preserves the origin of the input pointer. -/
example (b : BlockId) (off next : Int64) (origin : Option PtrOrigin) :
    (loop_cursor_at% (Val.ptr b off origin) next) = Val.ptr b next origin := rfl

/-- 1. Counted read-only `unsigned long` array sum:
`unsigned long sum_u64(const unsigned long *a, unsigned long n) {
   unsigned long acc = 0;
   for (unsigned long i = 0; i < n; i++) acc += a[i];
   return acc;
 }` -/
private def testSumU64Fn : FnDef where
  name := "sum_u64"
  retTy := .int .u64
  params := [
    { name := "a", ty := .ptr (.const_ (.int .u64)) },
    { name := "n", ty := .int .u64 }
  ]
  body := .block [
    .decls [{ name := "acc", ty := .int .u64, init? := some (.expr (.lit 0 .u64)) }],
    .decls [{ name := "i", ty := .int .u64, init? := none }],
    .forStmt
      (some (.assign .eq (.var "i") (.lit 0 .u64)))
      (some (.binary .lt (.var "i") (.var "n")))
      (some (.incDec .postInc (.var "i")))
      (.expr (.assign .addEq (.var "acc") (.index (.var "a") (.var "i")))),
    .returnStmt (some (.var "acc"))
  ]

private def testSumU64Spec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .u64)), .int .u64]
  retTy := .int .u64
  ghost := BlockId × BitVec 64
  pre := fun g args => hpure (args = [.ptr g.1 0, .int .u64 g.2])
  ro := fun g _ F => FArr tags F g.1 (.int .u64) g.2.toNat
  post := fun _ _ rv => hpure (RetCanon (.int .u64) rv)

private theorem test_sum_u64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "sum_u64" testSumU64Fn (testSumU64Spec prog.tags) := by
  c_loop_counted_scan

/-- 2. Counted read-only byte scan with early exit (modeled directly after libpsl `mem_is_ascii`):
`int mem_is_ascii(const char *s, unsigned long n) {
   for (; n; n--) if (*((const unsigned char *)s++) >= 128) return 0;
   return 1;
 }` -/
private def testMemIsAsciiFn : FnDef where
  name := "mem_is_ascii"
  retTy := .int .i32
  params := [
    { name := "s", ty := .ptr (.const_ (.int .i8)) },
    { name := "n", ty := .int .u64 }
  ]
  body := .block [
    .forStmt
      none
      (some (.var "n"))
      (some (.incDec .postDec (.var "n")))
      (.ifStmt
        (.binary .ge (.deref (.cast (.ptr (.const_ (.int .u8))) (.incDec .postInc (.var "s"))))
          (.lit 128))
        (.returnStmt (some (.lit 0)))
        none),
    .returnStmt (some (.lit 1))
  ]

private def testMemIsAsciiSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .int .u64]
  retTy := .int .i32
  ghost := BlockId × BitVec 64
  pre := fun g args => hpure (args = [.ptr g.1 0, .int .u64 g.2])
  ro := fun g _ F => FArr tags F g.1 (.int .i8) g.2.toNat
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

private theorem test_mem_is_ascii_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "mem_is_ascii" testMemIsAsciiFn (testMemIsAsciiSpec prog.tags) := by
  c_loop_counted_scan

/-- 3. NUL-terminated C-string `strlen`-style scan:
`unsigned long my_strlen(const char *s) {
   const char *p = s;
   while (*p) p++;
   return (unsigned long)(p - s);
 }` -/
private def testMyStrlenFn : FnDef where
  name := "my_strlen"
  retTy := .int .u64
  params := [{ name := "s", ty := .ptr (.const_ (.int .i8)) }]
  body := .block [
    .decls [{ name := "p", ty := .ptr (.const_ (.int .i8)), init? := some (.expr (.var "s")) }],
    .whileStmt (.deref (.var "p")) (.expr (.incDec .postInc (.var "p"))),
    .returnStmt (some (.cast (.int .u64) (.binary .sub (.var "p") (.var "s"))))
  ]

private def testMyStrlenSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u64
  ghost := StrG
  pre := fun g args => hpure (args = [.ptr g.b (Int64.ofInt g.o)])
  ro := fun g _ F => CStr tags F g.b (.int .i8) g.o g.n
  post := fun _ _ rv => hpure (RetCanon (.int .u64) rv)

private theorem test_my_strlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "my_strlen" testMyStrlenFn (testMyStrlenSpec prog.tags) := by
  c_loop_cstr_scan

/-- 4. NUL-terminated C-string ASCII predicate (modeled directly after libpsl `str_is_ascii`):
`int str_is_ascii(const char *s) {
   while (*s && *((const unsigned char *)s) < 128) s++;
   return !*s;
 }` -/
private def testStrIsAsciiFn : FnDef where
  name := "str_is_ascii"
  retTy := .int .i32
  params := [{ name := "s", ty := .ptr (.const_ (.int .i8)) }]
  body := .block [
    .whileStmt
      (.logAnd (.deref (.var "s"))
        (.binary .lt (.deref (.cast (.ptr (.const_ (.int .u8))) (.var "s"))) (.lit 128)))
      (.expr (.incDec .postInc (.var "s"))),
    .returnStmt (some (.unary .logNot (.deref (.var "s"))))
  ]

private def testStrIsAsciiSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .i32
  ghost := StrG
  pre := fun g args => hpure (args = [.ptr g.b (Int64.ofInt g.o)])
  ro := fun g _ F => CStr tags F g.b (.int .i8) g.o g.n
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

private theorem test_str_is_ascii_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "str_is_ascii" testStrIsAsciiFn (testStrIsAsciiSpec prog.tags) := by
  c_loop_cstr_scan

/-- 5. Bounded prefix fill (modeled directly after `Example.Bytes.fill`):
`void fill_u8(unsigned char *dst, unsigned long n, unsigned char v) {
   unsigned long i;
   for (i = 0; i < n; i++) dst[i] = v;
 }` -/
private def testFillU8Fn : FnDef where
  name := "fill_u8"
  retTy := .void
  params := [
    { name := "dst", ty := .ptr (.int .u8) },
    { name := "n", ty := .int .u64 },
    { name := "v", ty := .int .u8 }
  ]
  body := .block [
    .decls [{ name := "i", ty := .int .u64, init? := none }],
    .forStmt
      (some (.assign .eq (.var "i") (.lit 0 .u64)))
      (some (.binary .lt (.var "i") (.var "n")))
      (some (.incDec .postInc (.var "i")))
      (.expr (.assign .eq (.index (.var "dst") (.var "i")) (.var "v")))
  ]

private def testFillU8Spec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .u8), .int .u64, .int .u8]
  retTy := .void
  ghost := AllocKind × BlockId × BitVec 64 × BitVec 8 × (Nat → Option Val)
  pre := fun g args h =>
    args = [.ptr g.2.1 0, .int .u64 g.2.2.1, .int .u8 g.2.2.2.1] ∧
    arr tags g.1 g.2.1 (.int .u8) g.2.2.1.toNat g.2.2.2.2 h
  post := fun g _ rv h =>
    rv = .void ∧ ∃ vals',
      arr tags g.1 g.2.1 (.int .u8) g.2.2.1.toNat vals' h ∧
      PrefixEq vals' g.2.2.1.toNat (.int .u8 g.2.2.2.1)

private theorem test_fill_u8_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "fill_u8" testFillU8Fn (testFillU8Spec prog.tags) := by
  c_loop_buf_fill

/-- 6. Bounded prefix copy (`for (unsigned long i = 0; i < n; i++) dst[i] = src[i];`): -/
private def testCopyU8Fn : FnDef where
  name := "copy_u8"
  retTy := .void
  params := [
    { name := "dst", ty := .ptr (.int .u8) },
    { name := "src", ty := .ptr (.const_ (.int .u8)) },
    { name := "n", ty := .int .u64 }
  ]
  body := .block [
    .decls [{ name := "i", ty := .int .u64, init? := none }],
    .forStmt
      (some (.assign .eq (.var "i") (.lit 0 .u64)))
      (some (.binary .lt (.var "i") (.var "n")))
      (some (.incDec .postInc (.var "i")))
      (.expr (.assign .eq (.index (.var "dst") (.var "i")) (.index (.var "src") (.var "i"))))
  ]

private def testCopyU8Spec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .u8), .ptr (.const_ (.int .u8)), .int .u64]
  retTy := .void
  ghost := AllocKind × BlockId × BlockId × BitVec 64 × (Nat → Option Val)
  pre := fun g args h =>
    args = [.ptr g.2.1 0, .ptr g.2.2.1 0, .int .u64 g.2.2.2.1] ∧
    arr tags g.1 g.2.1 (.int .u8) g.2.2.2.1.toNat g.2.2.2.2 h
  ro := fun g _ F => FArr tags F g.2.2.1 (.int .u8) g.2.2.2.1.toNat
  post := fun g _ rv h =>
    rv = .void ∧ ∃ vals',
      arr tags g.1 g.2.1 (.int .u8) g.2.2.2.1.toNat vals' h ∧
      PrefixInit vals' g.2.2.2.1.toNat

private theorem test_copy_u8_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "copy_u8" testCopyU8Fn (testCopyU8Spec prog.tags) := by
  c_loop_scan

end SelfTests

end C99.Logic
