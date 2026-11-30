import C99.Logic.Scalar

/-!
# Scalar Slots (`C99.Logic.Slot`)

`slot tags kd b ty v`: block `b` is exactly one scalar object of type `ty`, of
allocation kind `kd`, holding `v` (`none` = not yet initialised). Every local variable
and every parameter of a C function is such a slot. The rules below (read, write,
allocate, pop, parameter passing) are stated on the symbolic state `St`, so that a
proof about a function body never unfolds `Mem` again.

Slots are found by position, never by reasoning about block identifiers: two atoms of
the symbolic heap describe different blocks by construction.
-/

namespace C99.Logic

open C99 C99.Sem C99.Proof

/-- The integer case of `writeVal_scalar`. -/
private theorem writeVal_scalar_int (tags : TypeEnv) {m : Mem} {b : BlockId} {off : Int64}
    {k : IntKind} {v : Val} {blk : Block}
    (hst : Storable (.int k) v) (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hal : Mem.isAligned blk off k.align = true) (hin : Mem.inBounds blk off k.bytes = true) :
    ∃ m', writeVal m b off (.int k) v = some m' ∧
      readVal tags m' b off (.int k) = some (canonVal (.int k) v) := by
  cases v with
  | int k' bv =>
    have hin2 : Mem.inBounds blk off
        (Mem.encodeInt k (BitVec.ofInt k.bits (if k'.signed then bv.toInt else (bv.toNat : Int)))).length
          = true := by
      simpa [encodeInt_length] using hin
    obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hrw hin2
    have hwr : writeVal m b off (.int k) (.int k' bv) = some m' := by
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, CTy.intKind?, hal, hm', bind, Option.bind, valAsInt?]
    exact ⟨m', hwr, readVal_writeVal_int tags hb hst hwr⟩
  | undef | void | ptr _ _ | null | fnPtr _ | vaList _ => exact False.elim hst

/-- Storing any accepted value into a scalar object succeeds, and reading it back
returns its canonical form. -/
theorem writeVal_scalar (tags : TypeEnv) {m : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    {sk : ScalarKind} {v : Val} {blk : Block}
    (hsk : scalarKind? ty = some sk) (hnc : ty.isConst = false) (hst : Storable sk v)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hal : Mem.isAligned blk off sk.bytes = true) (hin : Mem.inBounds blk off sk.bytes = true) :
    ∃ m', writeVal m b off ty v = some m' ∧ readVal tags m' b off ty = some (canonVal sk v) := by
  suffices hmain : ∃ m', writeVal m b off ty.unqual v = some m' ∧
      readVal tags m' b off ty.unqual = some (canonVal sk v) by
    obtain ⟨m', h1, h2⟩ := hmain
    exact ⟨m', (writeVal_unqual hnc) ▸ h1, (readVal_unqual tags m' b off ty) ▸ h2⟩
  unfold scalarKind? at hsk
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
  · -- integers
    subst hsk
    exact writeVal_scalar_int tags hst hb hrw hal hin
  · -- object pointers
    subst hsk
    rename_i el
    have hin8 : ∀ bs : List MemByte, bs.length = 8 → Mem.inBounds blk off bs.length = true := by
      intro bs hl; rw [hl]; exact hin
    have mk : ∀ bs : List MemByte, bs.length = 8 →
        (∀ m', m.writeBytes b off bs = some m' → writeVal m b off (.ptr el) v = some m') →
        ∃ m', writeVal m b off (.ptr el) v = some m' ∧
          readVal tags m' b off (.ptr el) = some (canonVal .ptr v) := by
      intro bs hl hw
      obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hrw (hin8 bs hl)
      exact ⟨m', hw m' hm', readVal_writeVal_ptr tags hb hst (hw m' hm')⟩
    have hal' : Mem.isAligned blk off 8 = true := hal
    cases v with
    | null =>
      refine mk Mem.encodeNull (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind]
    | ptr pb poff =>
      refine mk (Mem.encodePtr pb poff) (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind]
    | int k bv =>
      have h0 : bv.toNat = 0 := hst
      refine mk Mem.encodeNull (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind, h0]
    | undef | void | fnPtr _ | vaList _ => exact False.elim hst
  · -- enumerations: stored as the integer kind that represents them
    subst hsk
    rename_i t u
    rw [writeVal_enumTy]
    simp only [readVal_enumTy]
    exact writeVal_scalar_int tags hst hb hrw hal hin
  · -- function pointers
    subst hsk
    rename_i r ps va
    have hin8 : ∀ bs : List MemByte, bs.length = 8 → Mem.inBounds blk off bs.length = true := by
      intro bs hl; rw [hl]; exact hin
    have mk : ∀ bs : List MemByte, bs.length = 8 →
        (∀ m', m.writeBytes b off bs = some m' → writeVal m b off (.fnPtr r ps va) v = some m') →
        ∃ m', writeVal m b off (.fnPtr r ps va) v = some m' ∧
          readVal tags m' b off (.fnPtr r ps va) = some (canonVal .fn v) := by
      intro bs hl hw
      obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hrw (hin8 bs hl)
      exact ⟨m', hw m' hm', readVal_writeVal_fn tags hb hst (hw m' hm')⟩
    have hal' : Mem.isAligned blk off 8 = true := hal
    cases v with
    | null =>
      refine mk Mem.encodeNull (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind]
    | fnPtr s =>
      refine mk (Mem.encodeFnPtr s) (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind]
    | int k bv =>
      have h0 : bv.toNat = 0 := hst
      refine mk Mem.encodeNull (by simp) (fun m' hm' => ?_)
      unfold writeVal
      simp [hb, CTy.unqual, CTy.isConst, hal', hm', bind, Option.bind, h0]
    | undef | void | ptr _ _ | vaList _ => exact False.elim hst
  · -- `_Bool`: any integer is accepted and stored as 0 or 1
    subst hsk
    cases v with
    | int k' bv =>
      have hin1 : Mem.inBounds blk off (Mem.encodeInt .u8
          (if (if k'.signed then bv.toInt else (bv.toNat : Int)) = 0 then 0 else 1)).length = true := by
        rw [encodeInt_length]; exact hin
      obtain ⟨m', hm'⟩ := writeBytes_eq_some hb hrw hin1
      have hwr : writeVal m b off .bool (.int k' bv) = some m' := by
        unfold writeVal
        simp [hb, CTy.unqual, CTy.isConst, bind, Option.bind, valAsInt?]
        exact hm'
      exact ⟨m', hwr, readVal_writeVal_bool tags hb hst hwr⟩
    | _ => exact False.elim hst

/-- Block `b` is one scalar object of type `ty` and kind `kd`, holding `v`. -/
def slot (tags : TypeEnv) (kd : AllocKind) (b : BlockId) (ty : CTy) (v : Option Val) : HProp :=
  fun h => ∃ blk, h = PMem.single b blk ∧
    blk.size = max 1 (sizeofTy tags ty) ∧ blk.perm = .rw ∧ blk.kind = kd ∧
    blk.baseAddr.toNat % max 1 (alignofTy tags ty) = 0 ∧
    ∀ x, v = some x → ∀ m : Mem, m.blocks b = some blk → readVal tags m b 0 ty = some x

private theorem slot_aligned {tags : TypeEnv} {ty : CTy} {sk : ScalarKind} {blk : Block}
    (hsk : scalarKind? ty = some sk)
    (hba : blk.baseAddr.toNat % max 1 (alignofTy tags ty) = 0) :
    Mem.isAligned blk 0 sk.bytes = true := by
  rw [isAligned_iff, Int64.toInt_zero]
  rw [alignofTy_scalar tags hsk] at hba
  have hp := sk.bytes_pos
  have hmax : max 1 sk.bytes = sk.bytes := by omega
  rw [hmax] at hba
  exact ⟨Int.le_refl 0, hp, by simpa using hba⟩

private theorem slot_inBounds {tags : TypeEnv} {ty : CTy} {sk : ScalarKind} {blk : Block}
    (hsk : scalarKind? ty = some sk)
    (hsz : blk.size = max 1 (sizeofTy tags ty)) :
    Mem.inBounds blk 0 sk.bytes = true := by
  rw [inBounds_iff, Int64.toInt_zero]
  rw [sizeofTy_scalar tags hsk] at hsz
  refine ⟨Int.le_refl 0, ?_⟩
  simp only [Int.toNat_zero, Nat.zero_add]
  omega

/-- Reading an initialised slot. -/
theorem St.slot_read {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {ty : CTy} {v : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (slot tags kd b ty (some v))) :
    readVal tags m b 0 ty = some v := by
  obtain ⟨h1, h2, ⟨blk, rfl, _, _, _, _, hval⟩, _, _, hH⟩ := hS.focus hi
  exact hval v rfl m (hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))))

/-- Writing a slot through any type `wty` that differs from the declared one only by
qualifiers and is not `const`. -/
theorem St.slot_write {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {ty wty : CTy} {v0 : Option Val} {sk : ScalarKind} {v : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (slot tags kd b ty v0))
    (hsk : scalarKind? ty = some sk) (hw : wty.unqual = ty.unqual) (hnc : wty.isConst = false)
    (hst : Storable sk v) :
    ∃ m', writeVal m b 0 wty v = some m' ∧
      St m' (replaceAt atoms i (slot tags kd b ty (some (canonVal sk v)))) F ∧
      m'.nextBlock = m.nextBlock := by
  obtain ⟨h1, h2, ⟨blk, rfl, hsz, hperm, hkind, hba, _⟩, hrest, hd, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hskw : scalarKind? wty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hw]; exact hsk
  obtain ⟨m', hwr, hrd⟩ := writeVal_scalar tags hskw hnc hst hb hperm
    (slot_aligned hsk hba) (slot_inBounds hsk hsz)
  obtain ⟨bs, _, hblk'⟩ := writeVal_blocks_eq hb hwr
  obtain ⟨hH', hd'⟩ := hH.update_single hd (fun x hx => writeVal_blocks_ne hwr hx) hblk'
  refine ⟨m', hwr, St.of_replace hi ?_ hrest hd' hH', writeVal_nextBlock hwr⟩
  refine ⟨_, rfl, hsz, hperm, hkind, hba, ?_⟩
  intro x hx m2 hm2
  cases hx
  rw [readVal_congr_blocks tags (hm2.trans hblk'.symm) 0 ty, ← readVal_unqual, ← hw, readVal_unqual]
  exact hrd

/-- Allocating a local: a fresh, uninitialised stack slot at the front. -/
theorem St.alloc_slot {tags : TypeEnv} {m m1 : Mem} {atoms : List HProp} {F : PMem} {ty : CTy}
    {base : UInt64} {bid : BlockId}
    {hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit} {hal : 0 < max 1 (alignofTy tags ty)}
    {hba : base.toNat % max 1 (alignofTy tags ty) = 0}
    (hS : St m atoms F)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba = (bid, m1)) :
    bid = m.nextBlock ∧ St m1 (slot tags .stack bid ty none :: atoms) F ∧
      m1.nextBlock = m.nextBlock + 1 := by
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m1 = (m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba).2 := (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz hal hba hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz hal hba)
  refine ⟨rfl, St.of_cons ⟨_, rfl, rfl, rfl, rfl, hba, ?_⟩ hl hd hH', rfl⟩
  intro x hx
  cases hx

theorem freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

theorem freeStack_cons (m : Mem) (b : BlockId) (bs : List BlockId) :
    m.freeStack (b :: bs) = (m.freeStack [b]).freeStack bs := by
  cases m with
  | mk blocks nextBlock fresh =>
    simp only [Mem.freeStack, Mem.mk.injEq, and_true]
    funext x
    by_cases hxb : x = b
    · subst hxb
      cases hbx : blocks x with
      | none => simp
      | some blk => by_cases hk : blk.kind = .stack <;> simp [hk]
    · simp [hxb]

/-- `A` describes exactly one block, `b`. -/
def IsBlock (b : BlockId) (A : HProp) : Prop := ∀ h, A h → ∃ blk, h = PMem.single b blk

theorem isBlock_slot {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {ty : CTy} {v : Option Val} :
    IsBlock b (slot tags kd b ty v) := by
  rintro h ⟨blk, rfl, _⟩
  exact ⟨blk, rfl⟩

/-- Give a name to the integer held in a slot: the symbolic heap then mentions the fresh
variable `w`, and the equation `w = v` says what it stands for. This keeps a value that is
computed in several steps small: state the bounds it satisfies, then drop the equation. -/
theorem St.name_int {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {ty : CTy} {k : IntKind} {v : BitVec k.bits}
    (hS : St m atoms F) (hi : nth? atoms i = some (slot tags kd b ty (some (.int k v)))) :
    ∃ w : BitVec k.bits, w = v ∧
      St m (replaceAt atoms i (slot tags kd b ty (some (.int k w)))) F := by
  obtain ⟨h1, h2, hA, hrest, hd, hH⟩ := hS.focus hi
  exact ⟨v, rfl, St.of_replace hi hA hrest hd hH⟩

/-- Leaving a scope pops one of its blocks, wherever its atom sits in the symbolic heap. -/
theorem St.pop_block {m : Mem} {b : BlockId} {A : HProp} {atoms : List HProp} {F : PMem} {i : Nat}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hA : IsBlock b A) :
    St (m.freeStack [b]) (removeAt atoms i) F := by
  obtain ⟨h1, h2, hA1, hrest, hd, hH⟩ := hS.focus hi
  obtain ⟨blk, rfl⟩ := hA h1 hA1
  exact ⟨h2, hrest, hH.drop_single hd (fun x hx =>
    freeStack_blocks_not_mem m [b] (by simpa using hx))⟩

/-- Leaving a scope pops one of its stack slots, wherever it sits in the symbolic heap. -/
theorem St.pop_at {tags : TypeEnv} {m : Mem} {b : BlockId} {ty : CTy} {v : Option Val}
    {atoms : List HProp} {F : PMem} {i : Nat}
    (hS : St m atoms F) (hi : nth? atoms i = some (slot tags .stack b ty v)) :
    St (m.freeStack [b]) (removeAt atoms i) F :=
  hS.pop_block hi isBlock_slot

/-- `atoms'` is `atoms` without the atoms of the blocks `bs`. -/
def PopSlots (tags : TypeEnv) : List BlockId → List HProp → List HProp → Prop
  | [], atoms, atoms' => atoms' = atoms
  | b :: bs, atoms, atoms' =>
    ∃ i A, nth? atoms i = some A ∧ IsBlock b A ∧ PopSlots tags bs (removeAt atoms i) atoms'

theorem St.pops {tags : TypeEnv} {m : Mem} {bs : List BlockId} {atoms atoms' : List HProp}
    {F : PMem} (hS : St m atoms F) (hp : PopSlots tags bs atoms atoms') :
    St (m.freeStack bs) atoms' F := by
  induction bs generalizing m atoms with
  | nil =>
    have : atoms' = atoms := hp
    subst this
    rw [freeStack_nil]; exact hS
  | cons b bs ih =>
    obtain ⟨i, A, hi, hA, hp'⟩ := hp
    rw [freeStack_cons]
    exact ih (St.pop_block hS hi hA) hp'

/-! ## Parameter passing -/

/-- Total version of `scalarKind?` used to state parameter slots. -/
def skOf (ty : CTy) : ScalarKind := (scalarKind? ty).getD .ptr

/-- Every parameter is a scalar and its argument can be stored in it. -/
def ParamsOK : List (Param × Val) → Prop
  | [] => True
  | (p, v) :: rest => (∃ sk, scalarKind? p.ty = some sk ∧ Storable sk v) ∧ ParamsOK rest

def paramSlots (tags : TypeEnv) : Nat → List (Param × Val) → List HProp → List HProp
  | _, [], acc => acc
  | nb, (p, v) :: rest, acc =>
    paramSlots tags (nb + 1) rest (slot tags .stack nb p.ty (some (canonVal (skOf p.ty) v)) :: acc)

def paramEnv : Nat → List (Param × Val) → Env → Env
  | _, [], env => env
  | nb, (p, _) :: rest, env => paramEnv (nb + 1) rest ((p.name, nb, p.ty) :: env)

def paramBlks : Nat → List (Param × Val) → List BlockId → List BlockId
  | _, [], blks => blks
  | nb, _ :: rest, blks => paramBlks (nb + 1) rest (nb :: blks)

private theorem max_one_pos (n : Nat) : 0 < max 1 n := by omega

/-- Parameter passing always succeeds for scalar parameters. -/
theorem push_exists {tags : TypeEnv} {pvs : List (Param × Val)} (hok : ParamsOK pvs)
    (m : Mem) (idx : Nat) (env : Env) (blks : List BlockId) :
    ∃ env' blks' m', pushCallParams tags m (fun _ => 0) idx pvs env blks = some (env', blks', m') := by
  induction pvs generalizing m idx env blks with
  | nil => exact ⟨env, blks, m, rfl⟩
  | cons pv rest ih =>
    obtain ⟨p, v⟩ := pv
    obtain ⟨⟨sk, hsk, hst⟩, hrest⟩ := hok
    have hsz : max 1 (sizeofTy tags p.ty) < ptrDiffLimit := by
      rw [sizeofTy_scalar tags hsk]
      have := sk.bytes_lt; have := sk.bytes_pos
      omega
    have hal : 0 < max 1 (alignofTy tags p.ty) := max_one_pos _
    have hba : ((fun _ : Nat => (0 : UInt64)) idx).toNat % max 1 (alignofTy tags p.ty) = 0 :=
      Nat.zero_mod _
    have hblk := alloc_blocks_eq m (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
      .rw .stack 0 (fun _ => .undef) hsz hal hba
    obtain ⟨m2, hwr, _⟩ := writeVal_scalar tags (off := 0) (v := v)
      ((scalarKind?_stripConst p.ty).trans hsk) (stripConst_isConst p.ty) hst hblk rfl
      (slot_aligned (tags := tags) (ty := p.ty) hsk hba) (slot_inBounds (tags := tags) (ty := p.ty) hsk rfl)
    rw [pushCallParams_cons (base := fun _ => 0) (idx := idx) hsz hal hba hwr]
    exact ih hrest m2 (idx + 1) _ _

/-- Parameter passing turns the argument list into stack slots at the front of the
symbolic state, and determines the callee's environment and block list. -/
theorem push_inv {tags : TypeEnv} {pvs : List (Param × Val)} (hok : ParamsOK pvs)
    {m m' : Mem} {base : Nat → UInt64} {idx : Nat} {env env' : Env} {blks blks' : List BlockId}
    {atoms : List HProp} {F : PMem}
    (hS : St m atoms F)
    (hpush : pushCallParams tags m base idx pvs env blks = some (env', blks', m')) :
    env' = paramEnv m.nextBlock pvs env ∧ blks' = paramBlks m.nextBlock pvs blks ∧
      St m' (paramSlots tags m.nextBlock pvs atoms) F := by
  induction pvs generalizing m idx env blks atoms with
  | nil =>
    simp only [pushCallParams_zero, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨rfl, rfl, rfl⟩ := hpush
    exact ⟨rfl, rfl, hS⟩
  | cons pv rest ih =>
    obtain ⟨p, v⟩ := pv
    obtain ⟨⟨sk, hsk, hst⟩, hrest⟩ := hok
    obtain ⟨hsz, hal, hba, m2, hwr, hpush'⟩ := pushCallParams_cons_inv hpush
    obtain ⟨_, hS1, hnb1⟩ := St.alloc_slot (ty := p.ty) hS (bid := m.nextBlock)
      (m1 := (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty)) .rw .stack
        (base idx) (fun _ => .undef) hsz hal hba).2) rfl
    obtain ⟨m2', hwr', hS2, hnb2⟩ := St.slot_write (i := 0) (wty := p.ty.stripConst) (v := v)
      hS1 rfl hsk (stripConst_unqual p.ty) (stripConst_isConst p.ty) hst
    rw [hwr] at hwr'
    cases hwr'
    have hnb : m2.nextBlock = m.nextBlock + 1 := hnb2.trans hnb1
    have hsko : skOf p.ty = sk := by simp [skOf, hsk]
    obtain ⟨he, hb, hS3⟩ := ih hrest (m := m2) hS2 hpush'
    rw [hnb] at he hb hS3
    refine ⟨he, hb, ?_⟩
    simpa [paramSlots, replaceAt, hsko] using hS3

end C99.Logic
