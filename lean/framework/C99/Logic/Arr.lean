import C99.Logic.Flow

/-!
# Owned Arrays (`C99.Logic.Arr`)

`arr tags kd b el len vals`: block `b` starts with `len` scalar objects of type `el`,
owned by the current function; element `i` holds `vals i` (`none` = not initialised).
A local array, a `malloc`ed buffer and a scalar slot (an array of length one) all have
this shape. Writing an element updates `vals` at that index and nothing else.
-/

namespace C99.Logic

open C99 C99.Sem C99.Proof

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
  · have hrb := readBytes_congr_range (len := 1) h1 h2 hsz hbytes
    simp only [hrb, bind, Option.bind]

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
  · simp only [hu, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, blk, _, ⟨kk, iv⟩, _, hw⟩ := h
    exact ⟨_, encodeInt_length _ _, hw⟩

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
    rw [ofInt_off_toInt (n := blk.size) h0 (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr (by omega))
      blk.sizeLt, Int.natCast_mul]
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
      rw [ofInt_off_toInt (n := blk.size) h0
        (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr (by omega)) blk.sizeLt,
        ← Int.natCast_mul]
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

/-! ## Array types -/

theorem sizeofTy_array (tags : TypeEnv) (el : CTy) (n : Nat) :
    sizeofTy tags (.array el (some n)) = n * sizeofTy tags el := by
  simp only [sizeofTy, sizeofAux]

theorem alignofTy_array (tags : TypeEnv) (el : CTy) (n : Option Nat) :
    alignofTy tags (.array el n) = alignofTy tags el := by
  simp only [alignofTy, alignofAux]

/-- Allocating a local array: a fresh stack block with no element initialised. -/
theorem St.alloc_arr {tags : TypeEnv} {m m1 : Mem} {atoms : List HProp} {F : PMem} {ty el : CTy}
    {len : Nat} {base : UInt64} {bid : BlockId}
    {hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit}
    {hal : 0 < max 1 (alignofTy tags ty)}
    {hba : base.toNat % max 1 (alignofTy tags ty) = 0}
    (hty : ty = .array el (some len))
    (hS : St m atoms F)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba = (bid, m1)) :
    bid = m.nextBlock ∧ St m1 (arr tags .stack bid el len (fun _ => none) :: atoms) F := by
  subst hty
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m1 = (m.alloc (max 1 (sizeofTy tags (.array el (some len))))
      (max 1 (alignofTy tags (.array el (some len)))) .rw .stack base (fun _ => .undef) hsz hal hba).2 :=
    (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz hal hba hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz hal hba)
  refine ⟨rfl, St.of_cons ⟨_, rfl, ?_, rfl, rfl, ?_, ?_⟩ hl hd hH'⟩
  · show len * sizeofTy tags el ≤ max 1 (sizeofTy tags (.array el (some len)))
    rw [sizeofTy_array]; omega
  · have := hba
    rw [alignofTy_array] at this
    exact this
  · intro i x _ hx
    cases hx

theorem isBlock_arr {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {el : CTy} {len : Nat}
    {vals : Nat → Option Val} : IsBlock b (arr tags kd b el len vals) := by
  rintro h ⟨blk, rfl, _⟩
  exact ⟨blk, rfl⟩

/-- Scope exit pops a local array. -/
theorem PopSlots.cons_arr {tags : TypeEnv} {b : BlockId} {bs : List BlockId} {el : CTy} {len : Nat}
    {vals : Nat → Option Val} {atoms atoms' : List HProp} {i : Nat}
    (hi : nth? atoms i = some (arr tags .stack b el len vals))
    (h : PopSlots tags bs (removeAt atoms i) atoms') :
    PopSlots tags (b :: bs) atoms atoms' :=
  ⟨i, _, hi, isBlock_arr, h⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Rules -/

/-- Declare a local array of scalars, uninitialised. -/
theorem SafeN.decl_arr {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {el : CTy} {len : Nat} {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hS : St m atoms F)
    (hty : d.ty = .array el (some len))
    (hsk : scalarKind? el = some sk)
    (hlen : len * sk.bytes < ptrDiffLimit)
    (hk : ∀ m1, St m1 (arr prog.tags .stack m.nextBlock el len (fun _ => none) :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env) (m.nextBlock :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [hty, sizeofTy_array, sizeofTy_scalar prog.tags hsk]
    have : 1 < ptrDiffLimit := by decide
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := by omega
  refine SafeN.of_localDecl_none hd hsz hal ?_
  intro base bid m1 hba halloc
  obtain ⟨rfl, hS1⟩ := St.alloc_arr hty hS halloc
  exact hk m1 hS1

/-- `a[i]` read, `a` an owned array: the element must be initialised. -/
theorem SafeN.arr_index_read {n : Nat} {ity pty el ael : CTy} {b : BlockId} {kd : AllocKind}
    {len j : Nat} {vals : Nat → Option Val} {sk : ScalarKind} {kk : IntKind} {bv : BitVec kk.bits}
    {idx : Int} {x : Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hsk : scalarKind? ael = some sk) (hidx : IntOf kk bv idx) (hmods : mods = [])
    (h0 : 0 ≤ idx) (h1 : idx < len) (hj : j = idx.toNat) (hv : vals j = some x)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) := by
  subst hmods hj
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hske : scalarKind? el = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hel]; exact hsk
  have hesz : sizeofTy prog.tags el = sk.bytes := sizeofTy_scalar _ hske
  have hasz : sizeofTy prog.tags ael = sk.bytes := sizeofTy_scalar _ hsk
  have hpos := sk.bytes_pos
  have hmax : (max 1 (sizeofTy prog.tags el : Int) : Int) = (sk.bytes : Int) := by
    rw [hesz]; exact Int.max_eq_right (by omega)
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg h0
  have hrd := hS.arr_read hi (j := idx.toNat) (by omega) hv
  rw [hcast, hasz] at hrd
  have hrd' : readVal prog.tags m b (Int64.ofInt (idx * (sk.bytes : Int))) el = some x := by
    rw [← readVal_unqual, hel, readVal_unqual]; exact hrd
  have hle : idx * (sk.bytes : Int) ≤ blk.size := by
    have h2 : idx.toNat * sk.bytes ≤ len * sk.bytes := Nat.mul_le_mul_right _ (by omega)
    rw [hasz] at hsz
    have h3 : ((idx.toNat * sk.bytes : Nat) : Int) ≤ (blk.size : Int) :=
      Int.ofNat_le.mpr (Nat.le_trans h2 hsz)
    rw [Int.natCast_mul, hcast] at h3
    exact h3
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) el idx =
      some (.ptr b (Int64.ofInt (idx * (sk.bytes : Int)))) := by
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
      (by rw [hmax]; exact Int.mul_nonneg h0 (Int.natCast_nonneg _)) (by rw [hmax]; exact hle)
    rw [hmax] at this
    exact this
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readPlace_scalar (mods := []) hske rfl hrd', bind, Option.bind]
  rfl

/-- `a[i]` read when every element below `lim` is known to be initialised. -/
theorem SafeN.arr_index_read_init {n : Nat} {ity pty el ael : CTy} {b : BlockId} {kd : AllocKind}
    {len lim : Nat} {vals : Nat → Option Val} {sk : ScalarKind} {kk : IntKind} {bv : BitVec kk.bits}
    {idx : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hinit : ∀ j, j < lim → ∃ x, vals j = some x)
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hsk : scalarKind? ael = some sk) (hidx : IntOf kk bv idx) (hmods : mods = [])
    (h0 : 0 ≤ idx) (h1 : idx < len) (h2 : idx < lim)
    (hk : ∀ x, vals idx.toNat = some x → Canon sk x → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) := by
  obtain ⟨x, hx⟩ := hinit idx.toNat (by omega)
  have hcan : Canon sk x := readVal_canon hsk (hS.arr_read hi (j := idx.toNat) (by omega) hx)
  exact SafeN.arr_index_read hS hi hpty hel hsk hidx hmods h0 h1 rfl hx (hk x hx hcan)

/-- `&a[i]` as the target of an assignment: the address of element `idx`. -/
theorem SafeN.arr_index_lval {n : Nat} {ity pty el ael : CTy} {b : BlockId} {kd : AllocKind}
    {len : Nat} {vals : Nat → Option Val} {sk : ScalarKind} {kk : IntKind} {bv : BitVec kk.bits}
    {idx : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = ael.unqual)
    (hsk : scalarKind? ael = some sk) (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ idx) (h1 : idx < len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (idx * (sk.bytes : Int))) el) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .lval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) := by
  obtain ⟨blk, hb, hsz⟩ := hS.arr_block hi
  have hske : scalarKind? el = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hel]; exact hsk
  have hesz : sizeofTy prog.tags el = sk.bytes := sizeofTy_scalar _ hske
  have hasz : sizeofTy prog.tags ael = sk.bytes := sizeofTy_scalar _ hsk
  have hpos := sk.bytes_pos
  have hmax : (max 1 (sizeofTy prog.tags el : Int) : Int) = (sk.bytes : Int) := by
    rw [hesz]; exact Int.max_eq_right (by omega)
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg h0
  have hle : idx * (sk.bytes : Int) ≤ blk.size := by
    have h2 : idx.toNat * sk.bytes ≤ len * sk.bytes := Nat.mul_le_mul_right _ (by omega)
    rw [hasz] at hsz
    have h3 : ((idx.toNat * sk.bytes : Nat) : Int) ≤ (blk.size : Int) :=
      Int.ofNat_le.mpr (Nat.le_trans h2 hsz)
    rw [Int.natCast_mul, hcast] at h3
    exact h3
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) el idx =
      some (.ptr b (Int64.ofInt (idx * (sk.bytes : Int)))) := by
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
      (by rw [hmax]; exact Int.mul_nonneg h0 (Int.natCast_nonneg _)) (by rw [hmax]; exact hle)
    rw [hmax] at this
    exact this
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readPlace, bind, Option.bind]
  rfl

/-- `a[i] = v`, `a` an owned array. The element must not have been modified earlier in the
same expression; other objects may have been (`out[n++] = v` modifies `n` while the
lvalue is evaluated). -/
theorem SafeN.arr_assign {n : Nat} {b : BlockId} {lty vty ael : CTy} {kd : AllocKind}
    {len j : Nat} {vals : Nat → Option Val} {v cv : Val} {sk : ScalarKind} {idx : Int}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (arr prog.tags kd b ael len vals))
    (hlty : lty.unqual = ael.unqual) (hsk : scalarKind? ael = some sk) (hnc : lty.isConst = false)
    (hmods : mods.conflicts b (Int64.ofInt (idx * (sk.bytes : Int))) (sizeofTy prog.tags lty) = false)
    (h0 : 0 ≤ idx) (h1 : idx < len) (hj : j = idx.toNat)
    (hcast : castVal m lty v = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (arr prog.tags kd b ael len (setAt vals j (some cv)))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (idx * (sk.bytes : Int)), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .eq b (Int64.ofInt (idx * (sk.bytes : Int))) lty :: fs)) ctx mods) env blks m os k) := by
  subst hj
  have hskl : scalarKind? lty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hlty]; exact hsk
  have hcan := castVal_canon hskl hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.arr_write hi hsk hlty hnc hcan.storable (j := idx.toNat) (by omega)
  rw [canonVal_of_canon hcan] at hS'
  rw [sizeofTy_scalar _ hsk, Int.toNat_of_nonneg h0] at hwr
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp only [hmods, Bool.not_false, guard_true, assignOpToBin?,
    writePlace_scalar hskl hcast hwr, bind, Option.bind]
  rfl

end

end C99.Logic
