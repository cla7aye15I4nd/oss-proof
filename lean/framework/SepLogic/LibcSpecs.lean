import SepLogic.Rules

/-!
# Ownership Specs for the Libc Model (`SepLogic.LibcSpecs`)

`FnSpec`s for external functions, proven valid *once* against the trusted relational
model `Machine.Libc.ExtStep`. After this file, a call to `malloc` / `calloc` / `free` is
an ordinary spec-table call: the allocator hands out or takes back a `heapBlock`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- A whole heap block of `sz` bytes whose contents are not tracked. -/
def heapBlock (b : BlockId) (sz : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = sz

def mallocSpec : FnSpec where
  paramTys := [.int .u64]
  retTy := .ptr .void
  pre := fun _ args h => (∃ n, args = [.int .u64 n]) ∧ h = PMem.empty
  post := fun _ args rv h =>
    (rv = .null ∧ h = PMem.empty) ∨
    ∃ b n, args = [.int .u64 n] ∧ rv = .ptr b 0 ∧ heapBlock b n.toNat h

def callocSpec : FnSpec where
  paramTys := [.int .u64, .int .u64]
  retTy := .ptr .void
  pre := fun _ args h => (∃ a b, args = [.int .u64 a, .int .u64 b]) ∧ h = PMem.empty
  post := fun _ _ rv h =>
    (rv = .null ∧ h = PMem.empty) ∨ ∃ b sz, rv = .ptr b 0 ∧ heapBlock b sz h

def freeSpec : FnSpec where
  paramTys := [.ptr .void]
  retTy := .void
  pre := fun _ args h =>
    (args = [.null] ∧ h = PMem.empty) ∨ ∃ b sz, args = [.ptr b 0] ∧ heapBlock b sz h
  post := fun _ _ _ h => h = PMem.empty

/-! ## Inversion of the model -/

private theorem alloc_outcome {mA mB : Mem} {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0} {bid : BlockId}
    (halloc : mA.alloc sz al .rw .heap base init hsz hal hba = (bid, mB)) :
    bid = mA.nextBlock ∧ mA.blocks mA.nextBlock = none ∧
      ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
        blk.size = sz ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b := by
  have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
  have hmB : mB = (mA.alloc sz al .rw .heap base init hsz hal hba).2 :=
    (congrArg Prod.snd halloc).symm
  subst hbid hmB
  exact ⟨rfl, mA.fresh _ (Nat.le_refl _), _, alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl,
    fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩

private def AllocOutcome (sz : Option Nat) (mA : Mem) (osA : OSState)
    (ret : Val) (mB : Mem) (osB : OSState) : Prop :=
  osB = osA ∧
  ((ret = .null ∧ mB = mA) ∨
   (ret = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
     ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
       (∀ n, sz = some n → blk.size = n) ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b))

private theorem extOk_malloc_inv {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) : AllocOutcome (some n.toNat) mA osA retA mB osB := by
  cases hext
  case malloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case malloc_ok k hsz base hba bid halloc =>
    injection hargs with hhead
    injection hhead with _ hbv
    have hkn : k = n.toNat := by
      have hto := congrArg BitVec.toNat hbv
      have hlt64 : k < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hto
    subst hkn
    obtain ⟨rfl, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩ := alloc_outcome halloc
    exact ⟨rfl, .inr ⟨rfl, hfresh, blk, hblk, hkind, hperm,
      (fun m hm => by cases hm; exact hsize), hother⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

private theorem extOk_calloc_inv {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "calloc") :
    AllocOutcome none mA osA retA mB osB := by
  cases hext
  case calloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case calloc_ok k n hsz base hba bid halloc =>
    obtain ⟨rfl, hfresh, blk, hblk, hkind, hperm, _, hother⟩ := alloc_outcome halloc
    exact ⟨rfl, .inr ⟨rfl, hfresh, blk, hblk, hkind, hperm, (fun m hm => by cases hm), hother⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "calloc" = "lseek" ∨ "calloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

private theorem mem_free_eq_some {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) : ∃ m', m.free b = some m' := by
  simp [Mem.free, hb, hk]

private theorem mem_free_other {m m' : Mem} {b : BlockId} (h : m.free b = some m') :
    ∀ b', b' ≠ b → m'.blocks b' = m.blocks b' := by
  simp only [Mem.free] at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    cases hk : blk.kind with
    | heap =>
      simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst m'
      intro b' hne
      simp [beq_false_of_ne hne]
    | stack | global => simp [hk] at h

private theorem extOk_free_inv {ptr : Val} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "free") (hargs : args = [ptr]) :
    retA = .void ∧ osB = osA ∧
      ((ptr = .null ∧ mB = mA) ∨ ∃ b, ptr = .ptr b 0 ∧ mA.free b = some mB) := by
  cases hext
  case free_null => injection hargs with hhead; exact ⟨rfl, rfl, .inl ⟨hhead.symm, rfl⟩⟩
  case free_ok b hfree =>
    injection hargs with hhead
    exact ⟨rfl, rfl, .inr ⟨b, hhead.symm, hfree⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "free" = "lseek" ∨ "free" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

/-! ## Validity against the model -/

section
variable {prog : Prog} {cfg : PointerConfig} {G : PMem}

theorem malloc_valid (hnfn : prog.fns "malloc" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "malloc" mallocSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub
    refine hub ⟨.null, m, os, ?_⟩
    have hn : BitVec.ofNat 64 bv.toNat = bv := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt bv.isLt
    simpa [hn] using Libc.ExtOk.malloc_null bv.toNat m os
  · intro ret m' os' hext
    obtain ⟨rfl, hcase⟩ := extOk_malloc_inv (n := bv) hext rfl rfl
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
    · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
    · obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
      rw [PMem.union_empty_right] at hH'
      exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize _ rfl⟩) hH'

/-- `malloc` declared with the parameter type `pty` (`size_t`, a typedef of `unsigned long`,
in a unit that sees the libc prototype). The call rule compares the declared parameter
types with those of the spec, so such a unit needs the spec at its own type; the contract
is the one of `mallocSpec`. -/
def mallocSpecAt (pty : CTy) : FnSpec := { mallocSpec with paramTys := [pty] }

theorem malloc_valid_at (pty : CTy) (hnfn : prog.fns "malloc" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "malloc" (mallocSpecAt pty) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub
    refine hub ⟨.null, m, os, ?_⟩
    have hn : BitVec.ofNat 64 bv.toNat = bv := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt bv.isLt
    simpa [hn] using Libc.ExtOk.malloc_null bv.toNat m os
  · intro ret m' os' hext
    obtain ⟨rfl, hcase⟩ := extOk_malloc_inv (n := bv) hext rfl rfl
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
    · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
    · obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
      rw [PMem.union_empty_right] at hH'
      exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize _ rfl⟩) hH'

theorem calloc_valid (hnfn : prog.fns "calloc" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "calloc" callocSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨⟨a, b, rfl⟩, rfl⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub
    refine hub ⟨.null, m, os, ?_⟩
    have ha : BitVec.ofNat 64 a.toNat = a := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt a.isLt
    have hb : BitVec.ofNat 64 b.toNat = b := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt b.isLt
    simpa [ha, hb] using Libc.ExtOk.calloc_null a.toNat b.toNat m os
  · intro ret m' os' hext
    obtain ⟨rfl, hcase⟩ := extOk_calloc_inv hext rfl
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hfresh, blk, hblk, hkind, hperm, _, hother⟩
    · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
    · obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
      rw [PMem.union_empty_right] at hH'
      exact hk _ _ _ _ (.inr ⟨_, blk.size, rfl, blk, rfl, hkind, hperm, rfl⟩) hH'

theorem free_valid (hnfn : prog.fns "free" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "free" freeSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  rcases hpre with ⟨rfl, rfl⟩ | ⟨b, sz, rfl, blk, rfl, hkind, _, _⟩
  · refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · exact fun hub => hub ⟨.void, m, os, Libc.ExtOk.free_null m os⟩
    · intro ret m' os' hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv (ptr := .null) hext rfl rfl
      rcases hcase with ⟨_, rfl⟩ | ⟨b, hb, _⟩
      · exact hk _ _ _ PMem.empty rfl hH
      · cases hb
  · have hb : m.blocks b = some blk := hH.block (PMem.single_self b blk)
    refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · obtain ⟨m', hfree⟩ := mem_free_eq_some hb hkind
      exact fun hub => hub ⟨.void, m', os, Libc.ExtOk.free_ok b m m' os hfree⟩
    · intro ret m' os' hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv (ptr := .ptr b 0) hext rfl rfl
      rcases hcase with ⟨hnull, _⟩ | ⟨b', hb', hfree⟩
      · cases hnull
      · cases hb'
        have hH0 : Holds m (PMem.union (PMem.single b blk) PMem.empty) F := by
          rw [PMem.union_empty_right]; exact hH
        exact hk _ _ _ PMem.empty rfl
          (hH0.drop_single (PMem.disj_empty_right _) (mem_free_other hfree))

end

/-- The allocator functions meet their ownership specs in `prog` under `ext`. A
library is verified against this hypothesis, never against the libc model itself. -/
structure LibcAlloc (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem) : Prop where
  malloc : ∀ n, FnValid prog cfg ext G n "malloc" mallocSpec
  calloc : ∀ n, FnValid prog cfg ext G n "calloc" callocSpec
  free : ∀ n, FnValid prog cfg ext G n "free" freeSpec

/-- The trusted libc model provides them, for any program that does not define them. -/
theorem LibcAlloc.of_model {prog : Prog} {cfg : PointerConfig} {G : PMem}
    (h1 : prog.fns "malloc" = none) (h2 : prog.fns "calloc" = none) (h3 : prog.fns "free" = none) :
    LibcAlloc prog cfg Libc.ExtStep G :=
  ⟨malloc_valid h1, calloc_valid h2, free_valid h3⟩

end C99.Logic
