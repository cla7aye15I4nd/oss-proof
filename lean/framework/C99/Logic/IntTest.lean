import C99.DSL.Code
import C99.Logic
import C99.DSL

/-!
# Framework self-test: integer operators with side conditions (`C99.Logic.IntTest`)

A small translation unit written for the purpose (it is not upstream code), one function
per rule of `C99.Logic.IntOps`: negation of an `int`, `long` arithmetic, a shift in
`long` by a symbolic count, and shifts of `unsigned long` and `unsigned` by symbolic
counts. Each body is run by `c_run` alone, so the test also shows that the rules are
reached through the executor's extension point `c_step_ext`.
-/

namespace C99.Logic.IntTest

open C99 C99.Sem C99.Logic C99.Proof

c_tu_begin itTU "inttest.c"

#[unproved]
c_fn static int negate(int x) {
  if (x < -15)
    return 0;
  return -x;
}

c_fn static long mask(int bits) {
  if (bits < 0 || bits > 16)
    return 0;
  return (1L << bits) - 1;
}

c_fn static unsigned long place(unsigned long v, unsigned int n) {
  if (n > 32)
    return 0;
  return (v << n) >> (n & 7);
}

c_fn static unsigned int place32(unsigned int v, int n) {
  if (n < 0 || n >= 32)
    return 0;
  return v << n;
}

c_tu_end itTU

/-! ## Specs: every function takes integers and owns nothing -/

def negateSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  pre := fun _ args h => (∃ x : BitVec 32, args = [.int .i32 x]) ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

def maskSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .int .i64
  pre := fun _ args h => (∃ x : BitVec 32, args = [.int .i32 x]) ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

def placeSpec : FnSpec where
  paramTys := [.int .u64, .int .u32]
  retTy := .int .u64
  pre := fun _ args h => (∃ (v : BitVec 64) (n : BitVec 32), args = [.int .u64 v, .int .u32 n]) ∧
    h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

def place32Spec : FnSpec where
  paramTys := [.int .u32, .int .i32]
  retTy := .int .u32
  pre := fun _ args h => (∃ v n : BitVec 32, args = [.int .u32 v, .int .i32 n]) ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

def specs : List (String × FnSpec) := [
  ("negate", negateSpec),
  ("mask", maskSpec),
  ("place", placeSpec),
  ("place32", place32Spec)
]

def Γ : SpecTable := SpecTable.ofList specs

/-- `prog` links the unit. -/
structure Linked (prog : Prog) : Prop where
  negate : prog.fns "negate" = some itTU_fn_negate
  mask : prog.fns "mask" = some itTU_fn_mask
  place : prog.fns "place" = some itTU_fn_place
  place32 : prog.fns "place32" = some itTU_fn_place32

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- info: unproved -/
#guard_msgs in
#c_proof_status itTU_fn_negate

/-- `-x` with `x ≥ -15`: `SafeN.neg_i32`. -/
#[proved]
theorem negate_body (n : Nat) :
    BodyValid prog cfg ext G n "negate" itTU_fn_negate negateSpec := by
  c_intro
  obtain ⟨⟨x, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_run
  all_goals c_exit (fun _ hl => hl)

/-- `(1L << bits) - 1` with `bits` in 0 .. 16: `SafeN.shl_i64`, then `SafeN.arith_i64`,
whose range condition needs the bound of the power of two. -/
theorem mask_body (n : Nat) :
    BodyValid prog cfg ext G n "mask" itTU_fn_mask maskSpec := by
  c_intro
  obtain ⟨⟨x, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_run
  any_goals c_exit (fun _ hl => hl)
  -- the subtraction is representable
  have hp := two_pow_bounds (sh := x.toInt.toNat) (N := 16) (by omega)
  have h1 : (BitVec.ofInt 64 1).toInt = 1 := by decide
  have h2 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  dsimp only [IntKind.bits]
  rw [h1, h2, Int.one_mul, ofInt64_toInt_of_range (by omega)]
  omega

/-- `(v << n) >> (n & 7)` on `unsigned long` with `n ≤ 32`: `SafeN.shl_u` and
`SafeN.shr_u` with counts of type `unsigned`. -/
theorem place_body (n : Nat) :
    BodyValid prog cfg ext G n "place" itTU_fn_place placeSpec := by
  c_intro
  obtain ⟨⟨v, c, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_run
  all_goals c_exit (fun _ hl => hl)

/-- `v << n` on `unsigned` with a count of type `int` in 0 .. 31. -/
theorem place32_body (n : Nat) :
    BodyValid prog cfg ext G n "place32" itTU_fn_place32 place32Spec := by
  c_intro
  obtain ⟨⟨v, c, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_run
  all_goals c_exit (fun _ hl => hl)

/-- **Every function of the unit is valid against its spec**, in any program that links it. -/
theorem inttest_safety (hL : Linked prog) : ∀ n, TableValid prog cfg ext G Γ n :=
  table_valid_ofList specs
    ⟨.body _ hL.negate ⟨rfl, rfl, rfl⟩ (fun n _ => negate_body n),
     .body _ hL.mask ⟨rfl, rfl, rfl⟩ (fun n _ => mask_body n),
     .body _ hL.place ⟨rfl, rfl, rfl⟩ (fun n _ => place_body n),
     .body _ hL.place32 ⟨rfl, rfl, rfl⟩ (fun n _ => place32_body n),
     trivial⟩

end

/-- The program consisting of the unit alone links it. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env) : Linked (mkProg [itTU] gEnv st) where
  negate := rfl
  mask := rfl
  place := rfl
  place32 := rfl

/-- info: proved for C99.Logic.IntTest.negateSpec by C99.Logic.IntTest.negate_body -/
#guard_msgs in
#c_proof_status itTU_fn_negate

-- An independently generated copy may reuse a theorem for the same definition.
c_tu_begin copyTU "copy.c"
#[proved(negate_body)]
c_fn static int negate(int x) {
  if (x < -15)
    return 0;
  return -x;
}
/-- error: the theorem proves a different function body -/
#guard_msgs in
#[proved(negate_body)]
c_fn static int changed(int x) { return x; }

c_tu_end copyTU

/-- info: proved for C99.Logic.IntTest.negateSpec by C99.Logic.IntTest.negate_body -/
#guard_msgs in
#c_proof_status copyTU_fn_negate

c_tu_begin reuseTU "reuse.c"
#[proved]
c_fn static int negate(int x) {
  if (x < -15)
    return 0;
  return -x;
}

/-- error: no registered body proof for this function; use #[unproved] or supply #[proved(theoremName)] -/
#guard_msgs in
#[proved]
c_fn static int missing(int x) { return x; }
c_tu_end reuseTU

#guard (c_proved_functions% reuseTU) == ["negate"]

-- Progress counts only the contract published for the function.
private def reviewedCopy : ReviewedFunction copyTU_fn_negate where
  contract := negateSpec
  signature := ⟨rfl, rfl, rfl⟩

private def differentPost : ReviewedFunction reuseTU_fn_negate where
  contract := { negateSpec with post := fun _ _ _ _ => False }
  signature := ⟨rfl, rfl, rfl⟩

c_reviewed_entry copyTU_fn_negate => reviewedCopy
c_reviewed_entry reuseTU_fn_negate => differentPost

#guard (c_checked_bodies%).contains ``copyTU_fn_negate
#guard !(c_checked_bodies%).contains ``reuseTU_fn_negate

end C99.Logic.IntTest
