import SepLogic.ObjPtr

/-!
# Allocation With Size and Alignment (`SepLogic.Alloc`)

`mallocSpec` of `SepLogic.LibcSpecs` hands out a `heapBlock b n`: enough to use the
block as bytes and to free it. To build an object in the block one also needs its
alignment, which the libc model fixes at 16. `mblock b n` records it, `mallocASpec` is
the spec of `malloc` that returns it, and `mallocA_valid` proves that spec against the
trusted model. `mblock.sobj` turns such a block into an owned struct object none of whose
members is initialised; `mblock.buf` forgets the alignment.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- A heap block as `malloc` returns it: `sz` bytes, owned, aligned for any object. -/
def mblock (b : BlockId) (sz : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = sz ∧
    blk.baseAddr.toNat % 16 = 0

theorem mblock.heapBlock {b : BlockId} {sz : Nat} {h : PMem} (hs : mblock b sz h) :
    heapBlock b sz h := by
  obtain ⟨blk, rfl, hk, hp, hsz, _⟩ := hs
  exact ⟨blk, rfl, hk, hp, hsz⟩

/-- The block as a byte buffer. -/
theorem mblock.buf {b : BlockId} {sz : Nat} {h : PMem} (hs : mblock b sz h) : buf .heap b sz h :=
  buf_heap_iff.mpr hs.heapBlock

/-- **A fresh block becomes an object.** A block from `malloc` that is large enough is an
owned struct object of any layout whose alignment divides 16; no member is initialised. -/
theorem mblock.sobj {tags : TypeEnv} {b : BlockId} {sz : Nat} {L : SLayout} {h : PMem}
    (hs : mblock b sz h) (hsize : L.size ≤ sz) (hal : 16 % L.align = 0) (hok : L.OK = true) :
    sobj tags .heap b L (fun _ => none) h := by
  obtain ⟨blk, rfl, hk, hp, hsz, hba⟩ := hs
  unfold C99.Logic.sobj
  refine ⟨blk, rfl, hp, hk, ⟨by omega, ?_, hok, ?_⟩⟩
  · exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_of_mod_eq_zero hba))
  · intro o f ty x _ hx
    cases hx

/-- `(size_t)(a * b)` for two `unsigned` values, as the executor computes it: the product
modulo 2³². -/
theorem u32_mul_as_size_toNat (a b : BitVec 32) :
    (BitVec.ofInt 64 ↑(BitVec.ofInt 32
      (↑(BitVec.ofInt 32 ↑a.toNat).toNat * ↑(BitVec.ofInt 32 ↑b.toNat).toNat)).toNat).toNat =
      a.toNat * b.toNat % 4294967296 := by
  have ha : BitVec.ofInt 32 ↑a.toNat = a := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb : BitVec.ofInt 32 ↑b.toNat = b := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ha, hb, ← Int.natCast_mul]
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  omega

/-- `malloc(n)`: null, or a fresh aligned block of `n` bytes. -/
def mallocASpec : FnSpec where
  paramTys := [.int .u64]
  retTy := .ptr .void
  pre := fun _ args h => (∃ n, args = [.int .u64 n]) ∧ h = PMem.empty
  post := fun _ args rv h =>
    (rv = .null ∧ h = PMem.empty) ∨
    ∃ b n, args = [.int .u64 n] ∧ rv = .ptr b 0 ∧ mblock b n.toNat h

private theorem extOk_malloc_inv {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
    ((retA = .null ∧ mB = mA) ∨
     (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
       ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
         blk.size = n.toNat ∧ blk.baseAddr.toNat % 16 = 0 ∧
         ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b)) := by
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
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc n.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _, alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl,
      rfl, rfl, hba, fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

section
variable {prog : Prog} {cfg : PointerConfig} {G : PMem}

/-- **`malloc` meets `mallocASpec` in the trusted libc model.** -/
theorem mallocA_valid (hnfn : prog.fns "malloc" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "malloc" mallocASpec := by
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
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hfresh, blk, hblk, hkind, hperm, hsize, hba, hother⟩
    · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
    · obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
      rw [PMem.union_empty_right] at hH'
      exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize, hba⟩) hH'

end

end C99.Logic
