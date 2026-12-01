import Machine
import SepLogic.Arr
import SepLogic.Rules

/-! Tracked struct layouts and scalar field ownership. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Layouts as data -/

/-- The tracked part of an object's layout. -/
structure SLayout where
  /-- `sizeof` the object. -/
  size : Nat
  /-- Its alignment. -/
  align : Nat
  /-- The scalar members the logic follows: name, byte offset, declared type. -/
  cells : List (String × Nat × CTy)

/-- The cell that starts at byte `o`. -/
def cellAtList : List (String × Nat × CTy) → Nat → Option (String × CTy)
  | [], _ => none
  | (f, o', ty) :: rest, o => if o' = o then some (f, ty) else cellAtList rest o

/-- Cells are scalars, in ascending order without overlap, aligned, inside the object,
and have distinct names. `lo` is the end of the cell before the list. -/
def cellsOK (size align : Nat) : Nat → List (String × Nat × CTy) → Bool
  | _, [] => true
  | lo, (f, o, ty) :: rest =>
    match scalarKind? ty with
    | some sk =>
      decide (lo ≤ o) && decide (o % sk.bytes = 0) && decide (align % sk.bytes = 0) &&
        decide (o + sk.bytes ≤ size) && !(rest.any (·.1 == f)) &&
        cellsOK size align (o + sk.bytes) rest
    | none => false

namespace SLayout

/-- The cell of member `f`: its offset and type. -/
def find (L : SLayout) (f : String) : Option (Nat × CTy) := L.cells.lookup f

/-- The cell that starts at byte `o`: its name and type. -/
def cellAt (L : SLayout) (o : Nat) : Option (String × CTy) := cellAtList L.cells o

/-- The layout is well formed; decided by computation. -/
def OK (L : SLayout) : Bool := decide (0 < L.align) && cellsOK L.size L.align 0 L.cells

end SLayout

theorem cellAtList_name : ∀ {cells : List (String × Nat × CTy)} {o : Nat} {f : String} {ty : CTy},
    cellAtList cells o = some (f, ty) → cells.any (·.1 == f) = true
  | [], _, _, _, h => by cases h
  | (f', o', ty') :: rest, o, f, ty, h => by
    simp only [cellAtList] at h
    split at h
    · cases h; simp
    · simp [cellAtList_name h]

private theorem cellsOK_cons {size align lo o : Nat} {f : String} {ty : CTy}
    {rest : List (String × Nat × CTy)} (h : cellsOK size align lo ((f, o, ty) :: rest) = true) :
    ∃ sk, scalarKind? ty = some sk ∧ lo ≤ o ∧ o % sk.bytes = 0 ∧ align % sk.bytes = 0 ∧
      o + sk.bytes ≤ size ∧ rest.any (·.1 == f) = false ∧
      cellsOK size align (o + sk.bytes) rest = true := by
  simp only [cellsOK] at h
  cases hsk : scalarKind? ty with
  | none => rw [hsk] at h; cases h
  | some sk =>
    rw [hsk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨sk, rfl, h1, h2, h3, h4, h5, h6⟩

theorem cellsOK_cell {size align : Nat} :
    ∀ {cells : List (String × Nat × CTy)} {lo o : Nat} {f : String} {ty : CTy},
      cellsOK size align lo cells = true → cellAtList cells o = some (f, ty) →
      ∃ sk, scalarKind? ty = some sk ∧ lo ≤ o ∧ o % sk.bytes = 0 ∧ align % sk.bytes = 0 ∧
        o + sk.bytes ≤ size
  | [], _, _, _, _, _, h => by cases h
  | (f', o', ty') :: rest, lo, o, f, ty, hok, h => by
    obtain ⟨sk, hsk, h1, h2, h3, h4, _, h6⟩ := cellsOK_cons hok
    simp only [cellAtList] at h
    split at h
    · next heq =>
      cases h; subst heq
      exact ⟨sk, hsk, h1, h2, h3, h4⟩
    · obtain ⟨sk2, a, b, c, d, e⟩ := cellsOK_cell h6 h
      exact ⟨sk2, a, by omega, c, d, e⟩

/-- Two different cells have different names and do not overlap. -/
theorem cellsOK_sep {size align : Nat} :
    ∀ {cells : List (String × Nat × CTy)} {lo o1 o2 : Nat} {f1 f2 : String} {ty1 ty2 : CTy}
      {sk1 sk2 : ScalarKind},
      cellsOK size align lo cells = true →
      cellAtList cells o1 = some (f1, ty1) → cellAtList cells o2 = some (f2, ty2) → o1 ≠ o2 →
      scalarKind? ty1 = some sk1 → scalarKind? ty2 = some sk2 →
      f1 ≠ f2 ∧ (o1 + sk1.bytes ≤ o2 ∨ o2 + sk2.bytes ≤ o1)
  | [], _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by cases h
  | (f', o', ty') :: rest, lo, o1, o2, f1, f2, ty1, ty2, sk1, sk2, hok, h1, h2, hne, hs1, hs2 => by
    obtain ⟨sk, hsk, _, _, _, _, hnm, hrest⟩ := cellsOK_cons hok
    simp only [cellAtList] at h1 h2
    by_cases e1 : o' = o1
    · have e2 : ¬ o' = o2 := fun e => hne (e1.symm.trans e)
      simp only [e1, ↓reduceIte] at h1
      simp only [e2, ↓reduceIte] at h2
      cases h1
      have hsk' : sk = sk1 := Option.some.inj (hsk.symm.trans hs1)
      subst hsk' e1
      obtain ⟨_, _, hlo, _⟩ := cellsOK_cell hrest h2
      refine ⟨?_, .inl hlo⟩
      intro heq
      subst heq
      rw [cellAtList_name h2] at hnm
      cases hnm
    · by_cases e2 : o' = o2
      · simp only [e1, ↓reduceIte] at h1
        simp only [e2, ↓reduceIte] at h2
        cases h2
        have hsk' : sk = sk2 := Option.some.inj (hsk.symm.trans hs2)
        subst hsk' e2
        obtain ⟨_, _, hlo, _⟩ := cellsOK_cell hrest h1
        refine ⟨?_, .inr hlo⟩
        intro heq
        subst heq
        rw [cellAtList_name h1] at hnm
        cases hnm
      · simp only [e1, ↓reduceIte] at h1
        simp only [e2, ↓reduceIte] at h2
        exact cellsOK_sep hrest h1 h2 hne hs1 hs2

/-! ## Member values -/

/-- Member values given as a list: the listed members are initialised. -/
def recOf (l : List (String × Val)) : String → Option Val := fun f => l.lookup f

/-- Replace the content of one member. -/
def setFld (vals : String → Option Val) (f : String) (v : Option Val) : String → Option Val :=
  fun g => if g = f then v else vals g

theorem setFld_same (vals : String → Option Val) (f : String) (v : Option Val) :
    setFld vals f v f = v := by
  simp [setFld]

theorem setFld_ne (vals : String → Option Val) {f g : String} (v : Option Val) (h : g ≠ f) :
    setFld vals f v g = vals g := by
  simp [setFld, h]

/-! ## The object atoms -/

/-- What block `blk`, at identifier `b`, must satisfy to hold an object laid out as `L`
whose member `f` contains `vals f`. -/
structure ObjBlk (tags : TypeEnv) (b : BlockId) (L : SLayout) (vals : String → Option Val)
    (blk : Block) : Prop where
  size : L.size ≤ blk.size
  align : blk.baseAddr.toNat % L.align = 0
  ok : L.OK = true
  read : ∀ o f ty x, L.cellAt o = some (f, ty) → vals f = some x →
    ∀ m : Mem, m.blocks b = some blk → readVal tags m b (Int64.ofInt (o : Int)) ty = some x

/-- Block `b` is an owned object laid out as `L`; member `f` holds `vals f`. -/
def sobj (tags : TypeEnv) (kd : AllocKind) (b : BlockId) (L : SLayout)
    (vals : String → Option Val) : HProp :=
  fun h => ∃ blk, h = PMem.single b blk ∧ blk.perm = .rw ∧ blk.kind = kd ∧ ObjBlk tags b L vals blk

/-- An uninitialized aggregate local can be viewed as a tracked struct with all
scalar fields unset. This changes only the logical description of the owned
block; allocation metadata and memory are unchanged. -/
theorem St.slot_as_sobj {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem}
    {i : Nat} {kd : AllocKind} {b : BlockId} {ty : CTy} {L : SLayout}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot tags kd b ty none))
    (hsize : L.size ≤ max 1 (sizeofTy tags ty))
    (halign : L.align = max 1 (alignofTy tags ty))
    (hOK : L.OK = true) :
    St m (replaceAt atoms i (sobj tags kd b L (fun _ => none))) F := by
  obtain ⟨h1, h2, hslot, hrest, hd, hH⟩ := hS.focus hi
  obtain ⟨blk, rfl, hblkSize, hperm, hkind, hbase, _⟩ := hslot
  have hObj : ObjBlk tags b L (fun _ => none) blk := by
    refine ⟨?_, ?_, hOK, ?_⟩
    · rw [hblkSize]; exact hsize
    · rw [halign]; exact hbase
    · intro o f fty x hc hx _ _
      simp at hx
  have hAtom : sobj tags kd b L (fun _ => none) (PMem.single b blk) :=
    ⟨blk, rfl, hperm, hkind, hObj⟩
  exact St.of_replace hi hAtom hrest hd hH

/-- Block `b` of the frame is a readable object laid out as `L`. -/
def FObj (tags : TypeEnv) (F : PMem) (b : BlockId) (L : SLayout) (vals : String → Option Val) :
    Prop :=
  ∃ blk, F b = some blk ∧ ObjBlk tags b L vals blk

/-- In memory `m`, block `b` is a readable object laid out as `L`. An owned object and
an object of the frame both give this; the read rules ask for nothing more. -/
def ObjIn (tags : TypeEnv) (m : Mem) (b : BlockId) (L : SLayout) (vals : String → Option Val) :
    Prop :=
  ∃ blk, m.blocks b = some blk ∧ ObjBlk tags b L vals blk

theorem FObj.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} (h : FObj tags F b L vals) (hsub : PMem.Sub F F') :
    FObj tags F' b L vals := by
  obtain ⟨blk, hF, hob⟩ := h
  exact ⟨blk, hsub b blk hF, hob⟩

/-- Forget what some members contain. -/
theorem sobj_weaken {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals vals' : String → Option Val} (hsub : ∀ f x, vals' f = some x → vals f = some x)
    {h : PMem} (hs : sobj tags kd b L vals h) : sobj tags kd b L vals' h := by
  obtain ⟨blk, rfl, hperm, hkind, hob⟩ := hs
  exact ⟨blk, rfl, hperm, hkind, hob.size, hob.align, hob.ok,
    fun o f ty x hc hx => hob.read o f ty x hc (hsub f x hx)⟩

/-- Every listed member holds the listed value. -/
def AllSet (vals : String → Option Val) : List (String × Val) → Prop
  | [] => True
  | (f, v) :: rest => vals f = some v ∧ AllSet vals rest

private theorem lookup_allSet {vals : String → Option Val} :
    ∀ {l : List (String × Val)} {f : String} {x : Val},
      AllSet vals l → l.lookup f = some x → vals f = some x
  | [], _, _, _, h => by cases h
  | (k, v) :: rest, f, x, hall, h => by
    simp only [List.lookup] at h
    split at h
    · next heq =>
      have hk : f = k := by simpa using heq
      cases h
      subst hk
      exact hall.1
    · exact lookup_allSet hall.2 h

/-- Present an object as a list of member values (what a callee's spec asks for): each
listed member must hold the listed value; what else is known is forgotten. -/
theorem sobj_of_rec {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {l : List (String × Val)} {h : PMem}
    (hs : sobj tags kd b L vals h) (hall : AllSet vals l) : sobj tags kd b L (recOf l) h :=
  sobj_weaken (fun _ _ hx => lookup_allSet hall hx) hs

theorem isBlock_sobj {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} : IsBlock b (sobj tags kd b L vals) := by
  rintro h ⟨blk, rfl, _⟩
  exact ⟨blk, rfl⟩

/-- Scope exit pops a local struct. -/
theorem PopSlots.cons_sobj {tags : TypeEnv} {b : BlockId} {bs : List BlockId} {L : SLayout}
    {vals : String → Option Val} {atoms atoms' : List HProp} {i : Nat}
    (hi : nth? atoms i = some (sobj tags .stack b L vals))
    (h : PopSlots tags bs (removeAt atoms i) atoms') :
    PopSlots tags (b :: bs) atoms atoms' :=
  ⟨i, _, hi, isBlock_sobj, h⟩

theorem ObjBlk.cell {tags : TypeEnv} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    {blk : Block} {o : Nat} {f : String} {ty : CTy}
    (h : ObjBlk tags b L vals blk) (hc : L.cellAt o = some (f, ty)) :
    ∃ sk, scalarKind? ty = some sk ∧ o % sk.bytes = 0 ∧ L.align % sk.bytes = 0 ∧
      o + sk.bytes ≤ L.size := by
  have hok := h.ok
  simp only [SLayout.OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨sk, hsk, _, h2, h3, h4⟩ := cellsOK_cell hok.2 hc
  exact ⟨sk, hsk, h2, h3, h4⟩

theorem ObjBlk.sep {tags : TypeEnv} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    {blk : Block} {o1 o2 : Nat} {f1 f2 : String} {ty1 ty2 : CTy} {sk1 sk2 : ScalarKind}
    (h : ObjBlk tags b L vals blk)
    (h1 : L.cellAt o1 = some (f1, ty1)) (h2 : L.cellAt o2 = some (f2, ty2)) (hne : o1 ≠ o2)
    (hs1 : scalarKind? ty1 = some sk1) (hs2 : scalarKind? ty2 = some sk2) :
    f1 ≠ f2 ∧ (o1 + sk1.bytes ≤ o2 ∨ o2 + sk2.bytes ≤ o1) := by
  have hok := h.ok
  simp only [SLayout.OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact cellsOK_sep hok.2 h1 h2 hne hs1 hs2



/-- A byte offset inside a block is represented exactly. -/
theorem ofNat_off_toInt {o n : Nat} (h : o ≤ n) (hn : n < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hn' : (o : Int) < 2 ^ 63 := by
    have : o < 2 ^ 63 := by simpa [ptrDiffLimit] using Nat.lt_of_le_of_lt h hn
    exact_mod_cast this
  exact int64_ofInt_toInt (by omega) hn'

private theorem add_mod_of_dvd {base A s o : Nat} (h1 : base % A = 0) (h2 : A % s = 0)
    (h3 : o % s = 0) : (base + o) % s = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1))
    (Nat.dvd_of_mod_eq_zero h3))

/-- Storing bytes into the cell of a member: if the new memory reads the member as `x'`,
the object is as before with that member holding `x'`. -/
theorem St.sobj_store {tags : TypeEnv} {m m' : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals : String → Option Val} {o : Nat}
    {f : String} {cty : CTy} {sk : ScalarKind} {bs : List MemByte} {x' : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj tags kd b L vals))
    (hc : L.cellAt o = some (f, cty)) (hsk : scalarKind? cty = some sk)
    (hwb : m.writeBytes b (Int64.ofInt (o : Int)) bs = some m') (hbl : bs.length = sk.bytes)
    (hrd : readVal tags m' b (Int64.ofInt (o : Int)) cty = some x') :
    St m' (replaceAt atoms i (sobj tags kd b L (setFld vals f (some x')))) F := by
  obtain ⟨h1, h2, ⟨blk, rfl, hperm, hkind, hob⟩, hrest, hd, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  obtain ⟨sk', hsk', hmod, hamod, hend⟩ := hob.cell hc
  have hske : sk' = sk := Option.some.inj (hsk'.symm.trans hsk)
  subst hske
  have hsz := hob.size
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofNat_off_toInt (n := blk.size) (by omega) blk.sizeLt
  have hoffn : (Int64.ofInt (o : Int)).toInt.toNat = o := by
    rw [hoff]; exact Int.toNat_natCast _
  have hblk' := writeBytes_blocks_eq hb hwb
  rw [hoffn, hbl] at hblk'
  obtain ⟨hH', hd'⟩ := hH.update_single hd (fun x hx => writeBytes_blocks_ne hwb hx) hblk'
  refine St.of_replace hi ?_ hrest hd' hH'
  refine ⟨_, rfl, hperm, hkind, ⟨hob.size, hob.align, hob.ok, ?_⟩⟩
  intro o' f' ty' x hc' hx m2 hm2
  by_cases ho : o' = o
  · subst ho
    rw [hc] at hc'
    cases hc'
    rw [setFld_same] at hx
    cases hx
    rw [readVal_congr_blocks tags (hm2.trans hblk'.symm)]
    exact hrd
  · obtain ⟨sk2, hsk2, _, _, hend2⟩ := hob.cell hc'
    obtain ⟨hfne, hdisj⟩ := hob.sep hc' hc ho hsk2 hsk
    rw [setFld_ne _ _ hfne] at hx
    have hold := hob.read o' f' ty' x hc' hx m hb
    rw [← hold]
    have hoff' : (Int64.ofInt (o' : Int)).toInt.toNat = o' := by
      rw [ofNat_off_toInt (n := blk.size) (by omega) blk.sizeLt]
      exact Int.toNat_natCast _
    refine readVal_congr_range tags hsk2 hm2 hb rfl rfl ?_
    intro q hq1 hq2
    rw [hoff'] at hq1 hq2
    have hdis : ¬ (o ≤ q ∧ q < o + sk'.bytes) := by omega
    simp [hdis]

/-- Writing a member through any type that differs from the declared one only by
qualifiers: only that member changes. -/
theorem St.sobj_write {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals : String → Option Val} {o : Nat}
    {f : String} {cty wty : CTy} {sk : ScalarKind} {v : Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj tags kd b L vals))
    (hc : L.cellAt o = some (f, cty)) (hsk : scalarKind? cty = some sk)
    (hw : wty.unqual = cty.unqual) (hnc : wty.isConst = false) (hst : Storable sk v) :
    ∃ m', writeVal m b (Int64.ofInt (o : Int)) wty v = some m' ∧
      St m' (replaceAt atoms i (sobj tags kd b L (setFld vals f (some (canonVal sk v))))) F ∧
      m'.nextBlock = m.nextBlock := by
  obtain ⟨h1, h2, ⟨blk, rfl, hperm, _, hob⟩, _, _, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hskw : scalarKind? wty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hw]; exact hsk
  obtain ⟨sk', hsk', hmod, hamod, hend⟩ := hob.cell hc
  have hske : sk' = sk := Option.some.inj (hsk'.symm.trans hsk)
  subst hske
  have hpos := sk'.bytes_pos
  have hsz := hob.size
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofNat_off_toInt (n := blk.size) (by omega) blk.sizeLt
  have hoffn : (Int64.ofInt (o : Int)).toInt.toNat = o := by
    rw [hoff]; exact Int.toNat_natCast _
  have hal : Mem.isAligned blk (Int64.ofInt (o : Int)) sk'.bytes = true := by
    rw [isAligned_iff, hoffn, hoff]
    exact ⟨Int.natCast_nonneg _, hpos, add_mod_of_dvd hob.align hamod hmod⟩
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) sk'.bytes = true := by
    rw [inBounds_iff, hoffn, hoff]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  obtain ⟨m', hwr, hrd⟩ := writeVal_scalar tags hskw hnc hst hb hperm hal hin
  obtain ⟨bs, hbl, hwb⟩ := writeVal_writeBytes_len hskw hwr
  have hrd' : readVal tags m' b (Int64.ofInt (o : Int)) cty = some (canonVal sk' v) := by
    rw [← readVal_unqual, ← hw, readVal_unqual]; exact hrd
  exact ⟨m', hwr, hS.sobj_store hi hc hsk hwb hbl hrd', writeVal_nextBlock hwr⟩



/-- Recover an object's block and layout from an owned atom. -/
theorem St.sobj_in {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj tags kd b L vals)) :
    ObjIn tags m b L vals := by
  obtain ⟨h1, h2, ⟨blk, rfl, _, _, hob⟩, _, _, hH⟩ := hS.focus hi
  exact ⟨blk, hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))), hob⟩

theorem ObjIn.read {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty : CTy} {x : Val}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, ty)) (hv : vals f = some x) :
    readVal tags m b (Int64.ofInt (o : Int)) ty = some x := by
  obtain ⟨blk, hb, hob⟩ := h
  exact hob.read o f ty x hc hv m hb

/-- A tracked scalar field can be read through the C place semantics. -/
theorem ObjIn.readPlace {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty cty : CTy} {x : Val} {mods : ModSet}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, cty))
    (hty : ty.unqual = cty.unqual) (hv : vals f = some x)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy tags ty) = false) :
    readPlace tags m mods .rval b (Int64.ofInt (o : Int)) ty = some (.rval x ty.decay) := by
  have hrd := ObjIn.read h hc hv
  obtain ⟨_, _, hob⟩ := h
  obtain ⟨sk, hsk, _⟩ := hob.cell hc
  have hskt : scalarKind? ty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hty]; exact hsk
  have hrd' : readVal tags m b (Int64.ofInt (o : Int)) ty = some x := by
    rw [← readVal_unqual, hty, readVal_unqual]
    exact hrd
  exact readPlace_scalar hskt hmods hrd'

def incDecDelta : IncDecOp → Int
  | .preInc | .postInc => 1
  | .preDec | .postDec => -1

def incDecIsPre : IncDecOp → Bool
  | .preInc | .preDec => true
  | .postInc | .postDec => false

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

theorem SafeN.arrow_lval {n : Nat} {pty sty fty : CTy} {b : BlockId} {p : Val} {fld : String} {foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b 0)
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (foff : Int)) fty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.arrowF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hp
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl, Int64.toInt_zero, Int.zero_add, readPlace, bind, Option.bind]
  rfl

theorem SafeN.member_lval0 {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64} {fld : String} {foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = 0)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (foff : Int)) fty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty) (.memberF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, Int64.toInt_zero, Int.zero_add, readPlace, bind, Option.bind]
  rfl

theorem SafeN.member_lval {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64} {fld : String} {o foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty) (.memberF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, ofNat_off_toInt (Nat.le_refl o) ho, ← Int.natCast_add, readPlace, bind,
    Option.bind]
  rfl

theorem SafeN.member_read0 {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64}
    {fld : String} {foff : Nat} {x : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = 0)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hrp : readPlace prog.tags m mods .rval b (Int64.ofInt (foff : Int)) fty =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty) (.memberF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, Int64.toInt_zero, Int.zero_add, hrp, bind, Option.bind]
  rfl

theorem SafeN.member_read {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64}
    {fld : String} {o foff : Nat} {x : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hrp : readPlace prog.tags m mods .rval b (Int64.ofInt ((o + foff : Nat) : Int)) fty =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty) (.memberF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, ofNat_off_toInt (Nat.le_refl o) ho, ← Int.natCast_add, hrp, bind, Option.bind]
  rfl


theorem SafeN.arrow_read {n : Nat} {pty sty fty : CTy} {b : BlockId} {p : Val}
    {fld : String} {foff : Nat} {x : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b 0)
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hrp : readPlace prog.tags m mods .rval b (Int64.ofInt (foff : Int)) fty =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.arrowF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hp
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl, Int64.toInt_zero, Int.zero_add, hrp, bind, Option.bind]
  rfl

theorem SafeN.cell_assign {n : Nat} {b : BlockId} {lty vty cty : CTy} {kd : AllocKind}
    {L : SLayout} {vals : String → Option Val} {f : String} {o : Nat} {off : Int64} {v cv : Val}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty))
    (hlty : lty.unqual = cty.unqual) (hnc : lty.isConst = false)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L (setFld vals f (some cv)))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b off lty :: fs))
        ctx mods) env blks m os k) := by
  subst hoff
  obtain ⟨sk, hsk, _⟩ := (St.sobj_in hS hi).elim fun _ h => h.2.cell hc
  have hskl : scalarKind? lty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hlty]; exact hsk
  have hcan := castVal_canon hskl hcast
  obtain ⟨m', hwr, hS', _⟩ :=  St.sobj_write hS hi hc hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hskl hcast hwr]

end

theorem SafeN.cell_inc_dec_converted {n : Nat} {b : BlockId} {lty nty cty : CTy} {kd : AllocKind}
    {op : IncDecOp} {L : SLayout} {vals : String → Option Val} {f : String} {o : Nat}
    {off : Int64} {old nv res : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty))
    (hlty : lty.unqual = cty.unqual) (hsk : scalarKind? cty = some sk) (hnc : lty.isConst = false)
    (hv : vals f = some old)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hop : applyBinary cfg prog.tags m .add old lty (.int .i32 (BitVec.ofInt 32 (incDecDelta op)))
      (.int .i32) = some (nv, nty))
    (hstore : Storable sk nv)
    (hres : (incDecIsPre op = true ∧ res = nv) ∨ (incDecIsPre op = false ∧ res = old))
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L (setFld vals f (some (canonVal sk nv))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hoff
  obtain ⟨m', hwr, hS', _⟩ := St.sobj_write (wty := lty) hS hi hc hsk hlty hnc hstore
  have hrd : readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact ObjIn.read (St.sobj_in hS hi) hc hv
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  cases op <;> simp [incDecIsPre] at hres <;> subst hres <;>
    simp [hmods, hrd, incDecDelta] at hop ⊢ <;> simp [hop, hwr, Option.bind]


end C99.Logic
