import Machine
import SepLogic.Rules
import SepLogic.Flow

/-! Owned arrays (`arr`) and their read/write rules. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Reading a scalar only looks at its own bytes -/

theorem readBytes_congr_range {m1 m2 : Mem} {b : BlockId} {blk1 blk2 : Block} {off : Int64}
    {len : Nat} (h1 : m1.blocks b = some blk1) (h2 : m2.blocks b = some blk2)
    (hsz : blk1.size = blk2.size)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + len → blk1.bytes i = blk2.bytes i) :
    m1.readBytes b off len = m2.readBytes b off len := by
  have hmap : (List.range len).map (fun i => blk1.bytes (off.toInt.toNat + i)) =
      (List.range len).map (fun i => blk2.bytes (off.toInt.toNat + i)) := by
    apply List.map_congr_left
    intro i hi
    have : i < len := List.mem_range.mp hi
    exact hbytes _ (Nat.le_add_right _ _) (by omega)
  simp only [Mem.readBytes, h1, h2, Mem.inBounds, hsz, hmap, bind, Option.bind]
  rfl

theorem isAligned_congr {blk1 blk2 : Block} (hba : blk1.baseAddr = blk2.baseAddr) (off : Int64)
    (al : Nat) : Mem.isAligned blk1 off al = Mem.isAligned blk2 off al := by
  simp only [Mem.isAligned, hba]

theorem readVal_congr_range (tags : TypeEnv) {m1 m2 : Mem} {b : BlockId} {blk1 blk2 : Block}
    {off : Int64} {ty : CTy} {sk : ScalarKind}
    (hsk : scalarKind? ty = some sk)
    (h1 : m1.blocks b = some blk1) (h2 : m2.blocks b = some blk2)
    (hsz : blk1.size = blk2.size) (hba : blk1.baseAddr = blk2.baseAddr)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sk.bytes →
      blk1.bytes i = blk2.bytes i) :
    readVal tags m1 b off ty = readVal tags m2 b off ty := by
  unfold scalarKind? at hsk
  unfold readVal
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk <;> subst hsk
  · rename_i k
    have hrb := readBytes_congr_range (len := k.bytes) h1 h2 hsz hbytes
    simp only [CTy.intKind?, CTy.unqual, h1, h2, isAligned_congr hba, hrb, bind, Option.bind]
  · have hrb := readBytes_congr_range (len := 8) h1 h2 hsz hbytes
    simp only [h1, h2, isAligned_congr hba, hrb, bind, Option.bind]
  · rename_i t u
    have hrb := readBytes_congr_range (len := (if u then IntKind.u32 else IntKind.i32).bytes)
      h1 h2 hsz hbytes
    simp only [CTy.intKind?, CTy.unqual, h1, h2, isAligned_congr hba, hrb, bind, Option.bind]
  · have hrb := readBytes_congr_range (len := 8) h1 h2 hsz hbytes
    simp only [h1, h2, isAligned_congr hba, hrb, bind, Option.bind]

/-- A scalar write stores exactly as many bytes as the object is wide. -/
theorem writeVal_writeBytes_len {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    {sk : ScalarKind} (hsk : scalarKind? ty = some sk) (h : writeVal m b off ty v = some m') :
    ∃ bs, bs.length = sk.bytes ∧ m.writeBytes b off bs = some m' := by
  unfold scalarKind? at hsk
  unfold writeVal at h
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk <;> subst hsk
  · rename_i k
    simp only [hu, CTy.intKind?, CTy.unqual, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, blk, _, _, rfl, _, _, ⟨kk, iv⟩, _, hw⟩ := h
    exact ⟨_, encodeInt_length _ _, hw⟩
  · simp only [hu, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, blk, _, _, _, hw⟩ := h
    cases v <;> simp at hw
    · obtain ⟨_, hw⟩ := hw; exact ⟨_, encodeNull_length, hw⟩
    · exact ⟨_, encodePtr_length _ _, hw⟩
    · exact ⟨_, encodeNull_length, hw⟩
  · rename_i t u
    simp only [hu, CTy.intKind?, CTy.unqual, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, blk, _, _, rfl, _, _, ⟨kk, iv⟩, _, hw⟩ := h
    exact ⟨_, encodeInt_length _ _, hw⟩
  · simp only [hu, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, blk, _, _, _, hw⟩ := h
    cases v <;> simp at hw
    · obtain ⟨_, hw⟩ := hw; exact ⟨_, encodeNull_length, hw⟩
    · exact ⟨_, encodeNull_length, hw⟩
    · exact ⟨_, encodeFnPtr_length _, hw⟩


/-! ## The array atom -/

/-- Block `b` starts with `len` scalar objects of type `el`; element `i` holds `vals i`. -/
def arr (tags : TypeEnv) (kd : AllocKind) (b : BlockId) (el : CTy) (len : Nat)
    (vals : Nat → Option Val) : HProp :=
  fun h => ∃ blk, h = PMem.single b blk ∧
    len * sizeofTy tags el ≤ blk.size ∧ blk.perm = .rw ∧ blk.kind = kd ∧
    blk.baseAddr.toNat % max 1 (alignofTy tags el) = 0 ∧
    ∀ i x, i < len → vals i = some x → ∀ m : Mem, m.blocks b = some blk →
      readVal tags m b (Int64.ofInt ((i : Int) * (sizeofTy tags el : Int))) el = some x

/-- Replace the content of one element. -/
def setAt (vals : Nat → Option Val) (j : Nat) (v : Option Val) : Nat → Option Val :=
  fun i => if i = j then v else vals i

theorem setAt_same (vals : Nat → Option Val) (j : Nat) (v : Option Val) : setAt vals j v j = v := by
  simp [setAt]

theorem setAt_ne (vals : Nat → Option Val) {i j : Nat} (v : Option Val) (h : i ≠ j) :
    setAt vals j v i = vals i := by
  simp [setAt, h]

/-! `setAt` is only ever taken apart with the two lemmas above; keeping it opaque stops
elaboration from unfolding it into a case analysis on the index. -/
attribute [irreducible] setAt

/-- The block behind an array atom, in the current memory. -/
theorem St.arr_block {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {el : CTy} {len : Nat} {vals : Nat → Option Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr tags kd b el len vals)) :
    ∃ blk, m.blocks b = some blk ∧ len * sizeofTy tags el ≤ blk.size := by
  obtain ⟨h1, h2, ⟨blk, rfl, hsz, _⟩, _, _, hH⟩ := hS.focus hi
  exact ⟨blk, hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))), hsz⟩

/-- Reading an initialised element. -/
theorem St.arr_read {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {el : CTy} {len j : Nat} {vals : Nat → Option Val} {x : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr tags kd b el len vals))
    (hj : j < len) (hv : vals j = some x) :
    readVal tags m b (Int64.ofInt ((j : Int) * (sizeofTy tags el : Int))) el = some x := by
  obtain ⟨h1, h2, ⟨blk, rfl, _, _, _, _, hval⟩, _, _, hH⟩ := hS.focus hi
  exact hval j x hj hv m (hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))))

/-- Writing an element through any type that differs from the element type only by
qualifiers: only that element changes. -/
theorem St.arr_write {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {el wty : CTy} {len j : Nat} {vals : Nat → Option Val}
    {sk : ScalarKind} {v : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr tags kd b el len vals))
    (hsk : scalarKind? el = some sk) (hw : wty.unqual = el.unqual) (hnc : wty.isConst = false)
    (hst : Storable sk v) (hj : j < len) :
    ∃ m', writeVal m b (Int64.ofInt ((j : Int) * (sizeofTy tags el : Int))) wty v = some m' ∧
      St m' (replaceAt atoms i (arr tags kd b el len (setAt vals j (some (canonVal sk v))))) F ∧
      m'.nextBlock = m.nextBlock := by
  obtain ⟨h1, h2, ⟨blk, rfl, hsz, hperm, hkind, hba, hval⟩, hrest, hd, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hskw : scalarKind? wty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hw]; exact hsk
  have hes : sizeofTy tags el = sk.bytes := sizeofTy_scalar tags hsk
  have hpos := sk.bytes_pos
  rw [hes] at hsz hval ⊢
  rw [alignofTy_scalar tags hsk] at hba
  have hmax : max 1 sk.bytes = sk.bytes := by omega
  rw [hmax] at hba
  -- the element lies inside the block
  have hjle : j * sk.bytes + sk.bytes ≤ len * sk.bytes := by
    have := Nat.mul_le_mul_right sk.bytes (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hoff : (Int64.ofInt ((j : Int) * (sk.bytes : Int))).toInt = ((j * sk.bytes : Nat) : Int) := by
    have h0 : (0 : Int) ≤ (j : Int) * (sk.bytes : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hptr : blk.size < 2 ^ 63 := by simpa [ptrDiffLimit] using blk.sizeLt
    have hhiN : j * sk.bytes < 2 ^ 63 := by
      have hjle' := Nat.mul_le_mul_right sk.bytes (Nat.le_of_lt hj)
      omega
    have hhi : ((j : Int) * (sk.bytes : Int)) < 2 ^ 63 := by exact_mod_cast hhiN
    have hlo : -(2 ^ 63 : Int) ≤ (j : Int) * (sk.bytes : Int) := by omega
    rw [int64_ofInt_toInt hlo hhi, Int.natCast_mul]
  have hoffn : (Int64.ofInt ((j : Int) * (sk.bytes : Int))).toInt.toNat = j * sk.bytes := by
    rw [hoff]; exact Int.toNat_natCast _
  have hal : Mem.isAligned blk (Int64.ofInt ((j : Int) * (sk.bytes : Int))) sk.bytes = true := by
    rw [isAligned_iff, hoffn, hoff]
    refine ⟨Int.natCast_nonneg _, hpos, ?_⟩
    rw [Nat.add_mul_mod_self_right]; exact hba
  have hin : Mem.inBounds blk (Int64.ofInt ((j : Int) * (sk.bytes : Int))) sk.bytes = true := by
    rw [inBounds_iff, hoffn, hoff]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  obtain ⟨m', hwr, hrd⟩ := writeVal_scalar tags hskw hnc hst hb hperm hal hin
  obtain ⟨bs, hbl, hwb⟩ := writeVal_writeBytes_len hskw hwr
  have hblk' := writeBytes_blocks_eq hb hwb
  rw [hoffn, hbl] at hblk'
  obtain ⟨hH', hd'⟩ := hH.update_single hd (fun x hx => writeVal_blocks_ne hwr hx) hblk'
  refine ⟨m', hwr, St.of_replace hi ?_ hrest hd' hH', writeVal_nextBlock hwr⟩
  refine ⟨_, rfl, by rw [hes]; exact hsz, hperm, hkind,
    by rw [alignofTy_scalar tags hsk, hmax]; exact hba, ?_⟩
  rw [hes]
  intro i' x hi' hx m2 hm2
  by_cases hij : i' = j
  · subst hij
    rw [setAt_same] at hx
    cases hx
    rw [readVal_congr_blocks tags (hm2.trans hblk'.symm), ← readVal_unqual, ← hw, readVal_unqual]
    exact hrd
  · rw [setAt_ne _ _ hij] at hx
    have hold := hval i' x hi' hx m hb
    rw [← hold]
    have hi'le : i' * sk.bytes + sk.bytes ≤ len * sk.bytes := by
      have := Nat.mul_le_mul_right sk.bytes (Nat.succ_le_of_lt hi')
      rwa [Nat.succ_mul] at this
    have hoff' : (Int64.ofInt ((i' : Int) * (sk.bytes : Int))).toInt.toNat = i' * sk.bytes := by
      have h0 : (0 : Int) ≤ (i' : Int) * (sk.bytes : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hptr : blk.size < 2 ^ 63 := by simpa [ptrDiffLimit] using blk.sizeLt
      have hhiN : i' * sk.bytes < 2 ^ 63 := by
        have hile' := Nat.mul_le_mul_right sk.bytes (Nat.le_of_lt hi')
        omega
      have hhi : ((i' : Int) * (sk.bytes : Int)) < 2 ^ 63 := by exact_mod_cast hhiN
      have hlo : -(2 ^ 63 : Int) ≤ (i' : Int) * (sk.bytes : Int) := by omega
      rw [int64_ofInt_toInt hlo hhi, ← Int.natCast_mul]
      exact Int.toNat_natCast _
    refine readVal_congr_range tags hsk hm2 hb rfl rfl ?_
    intro q hq1 hq2
    rw [hoff'] at hq1 hq2
    -- the two elements do not overlap
    have hdis : ¬ (j * sk.bytes ≤ q ∧ q < j * sk.bytes + sk.bytes) := by
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have := Nat.mul_le_mul_right sk.bytes (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right sk.bytes (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        omega
    simp [hdis]
