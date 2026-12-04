import SepLogic.Arr
import SepLogic.Arith
import SepLogic.LibcSpecs

/-!
# Struct Objects (`SepLogic.Struct`)

`sobj tags kd b L vals`: block `b` is an owned object laid out as `L`; the member `f`
holds `vals f` (`none` = not initialised, or not tracked). `FObj tags F b L vals` is the
read-only variant: the object stays in the caller's frame (`FnSpec.ro`), where it cannot
change and may be shared.

A layout `L : SLayout` is plain data: the size and alignment of the object and its
*cells*, the scalar members the logic follows, each with its byte offset and declared
type. Members that are not listed (arrays, nested aggregates, members a spec does not
care about) are part of the object but cannot be accessed through it. Everything a rule
needs to know about a layout is decided by computation on that data (`SLayout.OK`):
cells are scalars, in ascending order, disjoint, aligned, inside the object, and have
distinct names. No side condition of a rule is more than a lookup in a list.

The connection to the C type is separate: `HasLayout tags sty L` says that the member
access `p->f` on an object of type `sty` computes the offset and type `L` lists for `f`.
For a struct whose leading members are scalars it follows from the tag environment by
computation (`hasLayout_of_struct`), and so do the size and alignment of a struct of
scalars (`hasSize_of_struct`).

Pointers to an object are written `.ptr b 0`; the address of a member, and a place
inside the object, are `(b, Int64.ofInt o)` with `o : Nat` the byte offset.
-/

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

/-- A struct object on the heap is, for the allocator, a heap block: it can be freed. -/
theorem sobj_heapBlock {tags : TypeEnv} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    {h : PMem} (hs : sobj tags .heap b L vals h) : ∃ sz, heapBlock b sz h := by
  obtain ⟨blk, rfl, hperm, hkind, _⟩ := hs
  exact ⟨blk.size, blk, rfl, hkind, hperm, rfl⟩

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

theorem ObjBlk.align_pos {tags : TypeEnv} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {blk : Block} (h : ObjBlk tags b L vals blk) : 0 < L.align := by
  have hok := h.ok
  simp only [SLayout.OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1

/-- A byte offset inside a block is represented exactly. -/
theorem ofNat_off_toInt {o n : Nat} (h : o ≤ n) (hn : n < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) :=
  ofInt_off_toInt (Int.natCast_nonneg o) (Int.ofNat_le.mpr h) hn

private theorem add_mod_of_dvd {base A s o : Nat} (h1 : base % A = 0) (h2 : A % s = 0)
    (h3 : o % s = 0) : (base + o) % s = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1))
    (Nat.dvd_of_mod_eq_zero h3))

/-! ## Modifications earlier in the same expression

An access to a member does not conflict with an earlier modification of another atom, nor
with one of another member of the same object (`a->x = a->y = 0`): the two byte ranges
are disjoint, which is arithmetic on literals once the sizes are known. -/

/-- Every entry of `mods` is a block atom at a position other than `i`, or a byte range
`[o', o' + len')` disjoint from `[o, o + n)`. -/
def ModsCells (atoms : List HProp) (i : Nat) (o n : Nat) : ModSet → Prop
  | [] => True
  | e :: ms =>
    ((∃ j A, j ≠ i ∧ nth? atoms j = some A ∧ IsBlock e.bid A) ∨
      (∃ o' len' : Nat, e.off = Int64.ofInt (o' : Int) ∧ e.len = len' ∧ o' < ptrDiffLimit ∧
        o < ptrDiffLimit ∧ (o' + len' ≤ o ∨ o + n ≤ o'))) ∧ ModsCells atoms i o n ms

theorem St.no_conflict_cells {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {b : BlockId} {mods : ModSet} {o n n' : Nat}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hA : IsBlock b A) (hn : n = n')
    (hm : ModsCells atoms i o n' mods) :
    mods.conflicts b (Int64.ofInt (o : Int)) n = false := by
  subst hn
  obtain ⟨h, hl, _⟩ := hS
  induction mods with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨he, hrest⟩ := hm
    have ih' : ModSet.conflicts ms b (Int64.ofInt (o : Int)) n = false := ih hrest
    show ((e.bid == b && !(decide (e.off.toInt + e.len ≤ (Int64.ofInt (o : Int)).toInt) ||
        decide ((Int64.ofInt (o : Int)).toInt + n ≤ e.off.toInt))) ||
      ModSet.conflicts ms b (Int64.ofInt (o : Int)) n) = false
    rw [ih', Bool.or_false]
    rcases he with ⟨j, B, hji, hj, hB⟩ | ⟨o', len', hoff, hlen, ho', ho, hdis⟩
    · have hne : e.bid ≠ b := sepList_blocks_ne hl hji hj hi hB hA
      simp [beq_false_of_ne hne]
    · have h1 : (Int64.ofInt (o' : Int)).toInt = o' := ofNat_off_toInt (Nat.le_refl _) ho'
      have h2 : (Int64.ofInt (o : Int)).toInt = o := ofNat_off_toInt (Nat.le_refl _) ho
      rw [hoff, hlen, h1, h2]
      have hd : (decide ((o' : Int) + (len' : Nat) ≤ (o : Int)) ||
          decide ((o : Int) + (n : Nat) ≤ (o' : Int))) = true := by
        rcases hdis with h | h
        · have : (o' : Int) + (len' : Nat) ≤ (o : Int) := by omega
          simp [this]
        · have : (o : Int) + (n : Nat) ≤ (o' : Int) := by omega
          simp [this]
      rw [hd]
      simp

/-! ## What an object gives in the current memory -/

theorem St.sobj_in {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj tags kd b L vals)) :
    ObjIn tags m b L vals := by
  obtain ⟨h1, h2, ⟨blk, rfl, _, _, hob⟩, _, _, hH⟩ := hS.focus hi
  exact ⟨blk, hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))), hob⟩

theorem FObj.objIn {tags : TypeEnv} {F : PMem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {m : Mem} {atoms : List HProp}
    (h : FObj tags F b L vals) (hS : St m atoms F) : ObjIn tags m b L vals := by
  obtain ⟨blk, hF, hob⟩ := h
  exact ⟨blk, hS.frame_block hF, hob⟩

/-- Reading an object of the frame does not conflict with modifications of owned atoms. -/
theorem FObj.no_conflict {tags : TypeEnv} {F : PMem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {m : Mem} {atoms : List HProp} {mods : ModSet}
    (h : FObj tags F b L vals) (hS : St m atoms F) (hm : ModsOwned atoms mods)
    (off : Int64) (n : Nat) : mods.conflicts b off n = false := by
  obtain ⟨blk, hF, _⟩ := h
  exact hS.no_conflict_frame hF hm off n

/-- An owned object can be lent read-only: seen from a callee whose frame contains the
caller's heap, it is an object of the frame. -/
theorem FObj.of_owned {tags : TypeEnv} {atoms : List HProp} {h : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals : String → Option Val}
    (hl : sepList atoms h) (hi : nth? atoms i = some (sobj tags kd b L vals)) (F : PMem) :
    FObj tags (PMem.union h F) b L vals := by
  obtain ⟨h1, h2, _, rfl, ⟨blk, rfl, _, _, hob⟩, _⟩ := (sepList_nth hi).mp hl
  exact ⟨blk, PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self b blk)))), hob⟩

/-- Forget what some members of a frame object contain. -/
theorem FObj.weaken {tags : TypeEnv} {F : PMem} {b : BlockId} {L : SLayout}
    {vals vals' : String → Option Val} (h : FObj tags F b L vals)
    (hsub : ∀ f x, vals' f = some x → vals f = some x) : FObj tags F b L vals' := by
  obtain ⟨blk, hF, hob⟩ := h
  exact ⟨blk, hF, hob.size, hob.align, hob.ok,
    fun o f ty x hc hx => hob.read o f ty x hc (hsub f x hx)⟩

/-- Present a frame object as a list of member values (what a callee's `ro` asks for). -/
theorem FObj.of_rec {tags : TypeEnv} {F : PMem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {l : List (String × Val)} (h : FObj tags F b L vals)
    (hall : AllSet vals l) : FObj tags F b L (recOf l) :=
  h.weaken (fun _ _ hx => lookup_allSet hall hx)

theorem ObjIn.read {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty : CTy} {x : Val}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, ty)) (hv : vals f = some x) :
    readVal tags m b (Int64.ofInt (o : Int)) ty = some x := by
  obtain ⟨blk, hb, hob⟩ := h
  exact hob.read o f ty x hc hv m hb

/-- The content of an initialised member is canonical for the member's type. -/
theorem ObjIn.canon {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty : CTy} {x : Val} {sk : ScalarKind}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, ty)) (hv : vals f = some x)
    (hsk : scalarKind? ty = some sk) : Canon sk x :=
  readVal_canon hsk (h.read hc hv)

/-- The place of a cell, read through any type that differs from the declared one only
by qualifiers. -/
theorem ObjIn.readPlace {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty cty : CTy} {x : Val} {mods : ModSet}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, cty)) (hty : ty.unqual = cty.unqual)
    (hv : vals f = some x)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy tags ty) = false) :
    readPlace tags m mods .rval b (Int64.ofInt (o : Int)) ty = some (.rval x ty.decay) := by
  obtain ⟨blk, _, hob⟩ := id h
  obtain ⟨sk, hsk, _⟩ := hob.cell hc
  have hskt : scalarKind? ty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hty]; exact hsk
  have hrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some x := by
    rw [← readVal_unqual, hty, readVal_unqual]; exact h.read hc hv
  exact readPlace_scalar hskt hmods hrd

theorem readSelection_of_scalar_extent {tags m mods fs b off} {ty : CTy} {parent field origin}
    (h : ty.isArray = false) (hs : selectionOrigin tags m .rval false b off ty parent field = some origin) :
    readSelection tags m mods .rval fs b off ty parent field = readPlace tags m mods .rval b off ty := by
  simp [readSelection, subscriptAddress, hs, h]

theorem readSelection_of_array_extent {tags m mods fs b off} {ty : CTy} {parent field origin}
    (h : ty.isArray = true) (hs : selectionOrigin tags m .rval false b off ty parent field = some origin) :
    readSelection tags m mods .rval fs b off ty parent field = some (.rval (.ptr b off origin) ty.decay) := by
  simp [readSelection, subscriptAddress, hs, h]

/-- The place of an array member read as a value is the address of its first element;
no memory is read. -/
theorem readPlace_array {tags : TypeEnv} {m : Mem} {mods : ModSet} {b : BlockId} {off : Int64}
    {ty el : CTy} {len : Option Nat} (h : ty.unqual = .array el len) :
    Sem.readPlace tags m mods .rval b off ty = some (.rval (.ptr b off) ty.decay) := by
  simp [Sem.readPlace, h]

/-- A cell lies inside the block. -/
theorem ObjIn.off_le {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty : CTy}
    (h : ObjIn tags m b L vals) (hc : L.cellAt o = some (f, ty)) : o < ptrDiffLimit := by
  obtain ⟨blk, _, hob⟩ := h
  obtain ⟨sk, _, _, _, hend⟩ := hob.cell hc
  have := hob.size
  have := blk.sizeLt
  omega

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

/-- Allocating a local struct: a fresh stack block with no member initialised. -/
theorem St.alloc_sobj {tags : TypeEnv} {m m1 : Mem} {atoms : List HProp} {F : PMem} {ty : CTy}
    {L : SLayout} {base : UInt64} {bid : BlockId}
    {hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit}
    {hal : 0 < max 1 (alignofTy tags ty)}
    {hba : base.toNat % max 1 (alignofTy tags ty) = 0}
    (hsize : sizeofTy tags ty = L.size) (halign : alignofTy tags ty = L.align)
    (hok : L.OK = true)
    (hS : St m atoms F)
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba = (bid, m1)) :
    bid = m.nextBlock ∧ St m1 (sobj tags .stack bid L (fun _ => none) :: atoms) F := by
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m1 = (m.alloc (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack base
      (fun _ => .undef) hsz hal hba).2 := (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz hal hba hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz hal hba)
  have hpos : 0 < L.align := by
    have := hok
    simp only [SLayout.OK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  refine ⟨rfl, St.of_cons ⟨_, rfl, rfl, rfl, ⟨?_, ?_, hok, ?_⟩⟩ hl hd hH'⟩
  · show L.size ≤ max 1 (sizeofTy tags ty)
    omega
  · have := hba
    rw [halign, Nat.max_eq_right hpos] at this
    exact this
  · intro o f ty' x _ hx
    cases hx

/-! ## The C type behind a layout -/

/-- The tag environment lays the members listed in `L` out as `L` says: `p->f` on an
object of type `sty` is the cell of `f`. -/
structure HasLayout (tags : TypeEnv) (sty : CTy) (L : SLayout) : Prop where
  field : ∀ f o ty, L.find f = some (o, ty) → fieldLayout? tags sty f = some (o, ty)

/-- The tag environment gives objects of type `sty` the size and alignment of `L`. -/
structure HasSize (tags : TypeEnv) (sty : CTy) (L : SLayout) : Prop where
  size : sizeofTy tags sty = L.size
  align : alignofTy tags sty = L.align

theorem fieldLayout?_unqual (tags : TypeEnv) (ty : CTy) (f : String) :
    fieldLayout? tags ty.unqual f = fieldLayout? tags ty f := by
  unfold fieldLayout?
  rw [unqual_idemp]

/-- Member lookup through any type that is the struct up to `typedef`s and qualifiers. -/
theorem HasLayout.field' {tags : TypeEnv} {sty0 sty : CTy} {L : SLayout} {f : String} {o : Nat}
    {ty : CTy} (h : HasLayout tags sty0 L) (hu : sty.unqual = sty0.unqual)
    (hf : L.find f = some (o, ty)) : fieldLayout? tags sty f = some (o, ty) := by
  rw [← fieldLayout?_unqual, hu, fieldLayout?_unqual]
  exact h.field f o ty hf

theorem HasSize.size' {tags : TypeEnv} {sty0 sty : CTy} {L : SLayout} (h : HasSize tags sty0 L)
    (hu : sty.unqual = sty0.unqual) : sizeofTy tags sty = L.size := by
  rw [← sizeofTy_unqual, hu, sizeofTy_unqual]; exact h.size

theorem HasSize.align' {tags : TypeEnv} {sty0 sty : CTy} {L : SLayout} (h : HasSize tags sty0 L)
    (hu : sty.unqual = sty0.unqual) : alignofTy tags sty = L.align := by
  rw [← alignofTy_unqual, hu, alignofTy_unqual]; exact h.align

/-! ### Layouts computed from the tag environment -/

theorem findField_spec :
    ∃ find : TypeEnv → Nat → String → List (String × CTy) → Option (Nat × CTy),
      (∀ env tag flds f, env.lookup tag = some (.structDef flds) →
        fieldLayout? env (.structTy tag) f = find env 0 f flds) ∧
      (∀ env bo t, find env bo t [] = none) ∧
      (∀ env bo t n ty rest, find env bo t ((n, ty) :: rest) =
        (let fsz := sizeofTy env ty
         let fa := max 1 (alignofTy env ty)
         let start := memberBit bo (if ty.bitWidth?.isSome then fa else fsz) fa ty.bitWidth?
         if n == t then
           some (start / 8, match ty with | .bitField b w _ => .bitField b w (start % 8) | x => x)
         else find env (start + ty.bitWidth?.getD (8 * fsz)) t rest)) := by
  refine ⟨findStructField, ?_, ?_, ?_⟩
  · intro env tag flds f h
    unfold fieldLayout?
    simp only [CTy.unqual, h]
  · intro _ _ _; rfl
  · intro _ _ _ _ _ _; rfl

/-- A scalar member is not a bit-field. -/
private theorem scalar_not_bitField {ty : CTy} {sk : ScalarKind} (h : scalarKind? ty = some sk) :
    ty.bitWidth? = none ∧
      ∀ s, (match ty with | .bitField b w _ => CTy.bitField b w s | x => x) = ty := by
  cases ty <;> first
    | exact ⟨rfl, fun _ => rfl⟩
    | (simp [scalarKind?, CTy.unqual] at h)

theorem sizeofAux_scalar (tags : TypeEnv) (n : Nat) {ty : CTy} {sk : ScalarKind}
    (h : scalarKind? ty = some sk) : sizeofAux tags n ty = sk.bytes := by
  rw [← sizeofAux_unqual]
  unfold scalarKind? at h
  cases hu : ty.unqual <;> rw [hu] at h <;> simp at h
  · subst h; cases n <;> simp [sizeofAux, ScalarKind.bytes]
  · subst h; cases n <;> simp [sizeofAux, ScalarKind.bytes]
  · rename_i t u
    subst h
    cases u <;> cases n <;> simp [sizeofAux, ScalarKind.bytes, IntKind.bytes, IntKind.bits]
  · subst h; cases n <;> simp [sizeofAux, ScalarKind.bytes]

theorem alignofAux_scalar (tags : TypeEnv) (n : Nat) {ty : CTy} {sk : ScalarKind}
    (h : scalarKind? ty = some sk) : alignofAux tags n ty = sk.bytes := by
  rw [← alignofAux_unqual]
  unfold scalarKind? at h
  cases hu : ty.unqual <;> rw [hu] at h <;> simp at h
  · subst h; cases n <;> simp [alignofAux, ScalarKind.bytes, IntKind.align]
  · subst h; cases n <;> simp [alignofAux, ScalarKind.bytes]
  · rename_i t u
    subst h
    cases u <;> cases n <;> simp [alignofAux, ScalarKind.bytes, IntKind.bytes, IntKind.bits]
  · subst h; cases n <;> simp [alignofAux, ScalarKind.bytes]

/-- The cells of the leading scalar members of a member list. `bo` is the bit after the
members before the list. -/
def scalarPrefix : Nat → List (String × CTy) → List (String × Nat × CTy)
  | _, [] => []
  | bo, (n, ty) :: rest =>
    match scalarKind? ty with
    | none => []
    | some sk =>
      (n, alignUp ((bo + 7) / 8) sk.bytes, ty) ::
        scalarPrefix (8 * alignUp ((bo + 7) / 8) sk.bytes + 8 * sk.bytes) rest

/-- The bit after the last member and the alignment of a struct all of whose members
are scalars. -/
def scalarEnd : Nat → Nat → List (String × CTy) → Option (Nat × Nat)
  | bo, al, [] => some (bo, al)
  | bo, al, (_, ty) :: rest =>
    match scalarKind? ty with
    | none => none
    | some sk =>
      scalarEnd (8 * alignUp ((bo + 7) / 8) sk.bytes + 8 * sk.bytes) (max al sk.bytes) rest

private theorem scalarPrefix_find
    {find : TypeEnv → Nat → String → List (String × CTy) → Option (Nat × CTy)}
    (hcons : ∀ env bo t n ty rest, find env bo t ((n, ty) :: rest) =
      (let fsz := sizeofTy env ty
       let fa := max 1 (alignofTy env ty)
       let start := memberBit bo (if ty.bitWidth?.isSome then fa else fsz) fa ty.bitWidth?
       if n == t then
         some (start / 8, match ty with | .bitField b w _ => .bitField b w (start % 8) | x => x)
       else find env (start + ty.bitWidth?.getD (8 * fsz)) t rest))
    (env : TypeEnv) (f : String) (o : Nat) (ty : CTy) :
    ∀ (flds : List (String × CTy)) (bo : Nat),
      (scalarPrefix bo flds).lookup f = some (o, ty) → find env bo f flds = some (o, ty)
  | [], _, h => by cases h
  | (n, fty) :: rest, bo, h => by
    simp only [scalarPrefix] at h
    cases hsk : scalarKind? fty with
    | none => rw [hsk] at h; cases h
    | some sk =>
      rw [hsk] at h
      have hpos := sk.bytes_pos
      have hnb := scalar_not_bitField hsk
      rw [hcons]
      simp only [hnb.1, hnb.2, sizeofTy_scalar env hsk, alignofTy_scalar env hsk,
        Nat.max_eq_right hpos, memberBit, Option.getD_none,
        Nat.mul_div_cancel_left _ (show 0 < 8 by decide)]
      by_cases hn : n = f
      · subst hn
        simpa [List.lookup] using h
      · have h1 : (n == f) = false := beq_false_of_ne hn
        have h2 : (f == n) = false := beq_false_of_ne (fun e => hn e.symm)
        simp only [List.lookup, h2] at h
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact scalarPrefix_find hcons env f o ty rest _ h

private theorem lookup_append_of_some {α : Type} {l t : List (String × α)} {f : String} {v : α}
    (h : l.lookup f = some v) : (l ++ t).lookup f = some v := by
  induction l with
  | nil => cases h
  | cons c rest ih =>
    obtain ⟨k, x⟩ := c
    cases hk : (f == k) with
    | true => simp only [List.cons_append, List.lookup, hk] at h ⊢; exact h
    | false => simp only [List.cons_append, List.lookup, hk] at h ⊢; exact ih h

/-- **Member layout by computation.** If the cells of `L` are an initial part of the
leading scalar members of the struct `tag`, then `L` describes how the tag environment
lays those members out. Both hypotheses are closed by `rfl` for a concrete struct. -/
theorem hasLayout_of_struct {tags : TypeEnv} {tag : String} {flds : List (String × CTy)}
    {L : SLayout}
    (ht : tags.lookup tag = some (.structDef flds))
    (hcells : ∃ t, L.cells ++ t = scalarPrefix 0 flds) :
    HasLayout tags (.structTy tag) L := by
  obtain ⟨find, hfl, _, hcons⟩ := findField_spec
  obtain ⟨t, ht'⟩ := hcells
  refine ⟨fun f o ty hf => ?_⟩
  rw [hfl tags tag flds f ht]
  refine scalarPrefix_find hcons tags f o ty flds 0 ?_
  rw [← ht']
  exact lookup_append_of_some hf

private theorem sizeofStructFields_scalar (tags : TypeEnv) (n : Nat) :
    ∀ (flds : List (String × CTy)) (bo al e al' : Nat), scalarEnd bo al flds = some (e, al') →
      sizeofStructFields tags n bo al flds = alignUp ((e + 7) / 8) al'
  | [], bo, al, e, al', h => by
    simp only [scalarEnd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [sizeofStructFields]
  | (nm, fty) :: rest, bo, al, e, al', h => by
    simp only [scalarEnd] at h
    cases hsk : scalarKind? fty with
    | none => rw [hsk] at h; cases h
    | some sk =>
      rw [hsk] at h
      have hpos := sk.bytes_pos
      have hnb := scalar_not_bitField hsk
      have ih := sizeofStructFields_scalar tags n rest _ _ e al' h
      rw [← ih]
      simp only [sizeofStructFields, hnb.1, sizeofAux_scalar tags n hsk,
        alignofAux_scalar tags n hsk, Nat.max_eq_right hpos, Option.getD_none, Option.isSome_none,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, memberBit]

private theorem alignofFields_scalar (tags : TypeEnv) (n : Nat) :
    ∀ (flds : List (String × CTy)) (bo al e al' : Nat), scalarEnd bo al flds = some (e, al') →
      alignofFields tags n flds al = al'
  | [], bo, al, e, al', h => by
    simp only [scalarEnd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [alignofFields]
  | (nm, fty) :: rest, bo, al, e, al', h => by
    simp only [scalarEnd] at h
    cases hsk : scalarKind? fty with
    | none => rw [hsk] at h; cases h
    | some sk =>
      rw [hsk] at h
      have hnb := scalar_not_bitField hsk
      have ih := alignofFields_scalar tags n rest _ _ e al' h
      rw [← ih]
      simp only [alignofFields, hnb.1, alignofAux_scalar tags n hsk, Option.isSome_none,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- **Size and alignment by computation**, for a struct all of whose members are scalars. -/
theorem hasSize_of_struct {tags : TypeEnv} {tag : String} {flds : List (String × CTy)}
    {e al : Nat} {L : SLayout}
    (ht : tags.lookup tag = some (.structDef flds))
    (hend : scalarEnd 0 1 flds = some (e, al))
    (hsize : L.size = alignUp ((e + 7) / 8) al) (halign : L.align = al) :
    HasSize tags (.structTy tag) L := by
  constructor
  · rw [hsize, ← sizeofStructFields_scalar tags tags.length flds 0 1 e al hend]
    simp [sizeofTy, sizeofAux, ht]
  · rw [halign, ← alignofFields_scalar tags tags.length flds 0 1 e al hend]
    simp [alignofTy, alignofAux, ht]

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Rules: the place of a member -/

/-- `p->f` as a place (the target of an assignment, the operand of `&`). -/
theorem SafeN.arrow_lval {n : Nat} {pty sty fty : CTy} {b : BlockId} {p : Val} {fld : String} {foff : Nat}
    {origin parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b 0 parent)
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (foff : Int)) fty origin) fs) ctx mods) env blks m os k))
    (hsel : selectionOrigin prog.tags m .lval false b (Int64.ofInt (foff : Int)) fty parent (some fld) = some origin := by rfl)
    (hstruct : PtrOrigin.covers parent 0 (sizeofTy prog.tags sty) = true := by rfl) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.arrowF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hp
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl, Int64.toInt_zero, hstruct, guard_true, Int.zero_add, readSelection_lval_of_selection hsel, bind, Option.bind]
  rfl

/-- `s.f` as a place, `s` a variable. -/
theorem SafeN.member_lval0 {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64} {fld : String} {foff : Nat}
    {origin parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = 0)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (foff : Int)) fty origin) fs) ctx mods) env blks m os k))
    (hsel : selectionOrigin prog.tags m .lval false b (Int64.ofInt (foff : Int)) fty parent (some fld) = some origin := by rfl) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty parent) (.memberF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, Int64.toInt_zero, Int.zero_add, readSelection_lval_of_selection hsel, bind, Option.bind]
  rfl

/-- `e.f` as a place, `e` itself a member: the offsets add up. -/
theorem SafeN.member_lval {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64} {fld : String} {o foff : Nat}
    {origin parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty origin) fs) ctx mods)
        env blks m os k))
    (hsel : selectionOrigin prog.tags m .lval false b (Int64.ofInt ((o + foff : Nat) : Int)) fty parent (some fld) = some origin := by rfl) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty parent) (.memberF .lval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, ofNat_off_toInt (Nat.le_refl o) ho, ← Int.natCast_add, readSelection_lval_of_selection hsel, bind,
    Option.bind]
  rfl

/-! ## Rules: reading a member -/

/-- `p->f` read; `p` points to an object (owned or in the frame) whose member is
initialised. -/
theorem SafeN.arrow_read {n : Nat} {pty sty fty : CTy} {b : BlockId} {p : Val}
    {fld : String} {foff : Nat} {x : Val}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b 0 parent)
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hrp : readSelection prog.tags m mods .rval [] b (Int64.ofInt (foff : Int)) fty parent (some fld) =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k))
    (hstruct : PtrOrigin.covers parent 0 (sizeofTy prog.tags sty) = true := by rfl) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.arrowF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hp
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl, Int64.toInt_zero, hstruct, guard_true, Int.zero_add, readSelection_rval_frames fs, hrp, bind, Option.bind]
  rfl

/-- `s.f` read, `s` a variable. -/
theorem SafeN.member_read0 {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64}
    {fld : String} {foff : Nat} {x : Val}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = 0)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hrp : readSelection prog.tags m mods .rval [] b (Int64.ofInt (foff : Int)) fty parent (some fld) =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty parent) (.memberF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, Int64.toInt_zero, Int.zero_add, readSelection_rval_frames fs, hrp, bind, Option.bind]
  rfl

/-- `e.f` read, `e` itself a member (`p->a.b`, `s.a.b`). -/
theorem SafeN.member_read {n : Nat} {sty fty : CTy} {b : BlockId} {off : Int64}
    {fld : String} {o foff : Nat} {x : Val}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hrp : readSelection prog.tags m mods .rval [] b (Int64.ofInt ((o + foff : Nat) : Int)) fty parent (some fld) =
      some (.rval x fty.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off sty parent) (.memberF .rval fld :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl, ofNat_off_toInt (Nat.le_refl o) ho, ← Int.natCast_add, readSelection_rval_frames fs, hrp, bind, Option.bind]
  rfl

/-- `*q` read, `q` the address of a member (`q = &p->f`). -/
theorem SafeN.cell_deref {n : Nat} {pty el : CTy} {b : BlockId} {p : Val}
    {o : Nat} {x : Val}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b (Int64.ofInt (o : Int)) parent)
    (hpty : pty.unqual = .ptr el)
    (hrp : readSelection prog.tags m mods .rval [] b (Int64.ofInt (o : Int)) el parent none = some (.rval x el.decay))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval x el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os k) := by
  subst hp
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readSelection_rval_frames fs, hrp]

/-! ## Rules: writing a member -/

/-- Assignment to a member of an owned object, however its place was computed
(`p->f = v`, `s.f = v`, `*q = v`). -/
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
  obtain ⟨sk, hsk, _⟩ := (hS.sobj_in hi).elim fun _ h => h.2.cell hc
  have hskl : scalarKind? lty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hlty]; exact hsk
  have hcan := castVal_canon hskl hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.sobj_write hi hc hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hskl hcast hwr]

/-- Compound assignment (`+=`, `|=`, …) to a member of an owned object. -/
theorem SafeN.cell_assign_op {n : Nat} {b : BlockId} {lty vty nty cty : CTy} {kd : AllocKind}
    {op : AssignOp} {bop : BinOp} {L : SLayout} {vals : String → Option Val} {f : String}
    {o : Nat} {off : Int64} {old v nv cv : Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hbop : assignOpToBin? op = some bop)
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty))
    (hlty : lty.unqual = cty.unqual) (hnc : lty.isConst = false)
    (hv : vals f = some old)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hop : applyBinary cfg prog.tags m bop old lty v vty = some (nv, nty))
    (hcast : castVal m lty nv = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L (setFld vals f (some cv)))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF op b off lty :: fs))
        ctx mods) env blks m os k) := by
  subst hoff
  have hobj := hS.sobj_in hi
  obtain ⟨sk, hsk, _⟩ := hobj.elim fun _ h => h.2.cell hc
  have hskl : scalarKind? lty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hlty]; exact hsk
  have hrd : readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact hobj.read hc hv
  have hcan := castVal_canon hskl hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.sobj_write hi hc hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, hbop, hrd, hop, writePlace_scalar hskl hcast hwr]

/-- `++` / `--` on a member of an owned object, prefix or postfix. -/
theorem SafeN.cell_inc_dec {n : Nat} {origin : Option PtrOrigin} {b : BlockId} {lty nty cty : CTy} {kd : AllocKind}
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
    (hcan : Canon sk nv)
    (hres : (incDecIsPre op = true ∧ res = nv) ∨ (incDecIsPre op = false ∧ res = old))
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L (setFld vals f (some nv)))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off lty origin) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hoff
  obtain ⟨m', hwr, hS', _⟩ := hS.sobj_write (wty := lty) hi hc hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  have hrd : readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact (hS.sobj_in hi).read hc hv
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  cases op <;> simp [incDecIsPre] at hres <;> subst hres <;>
    simp [hmods, hrd, incDecDelta] at hop ⊢ <;> simp [hop, hwr, Option.bind]

/-- `++` / `--` on an `unsigned` member: it wraps. -/
theorem SafeN.cell_u32_inc_dec {n : Nat} {origin : Option PtrOrigin} {b : BlockId} {lty cty : CTy} {kd : AllocKind}
    {op : IncDecOp} {L : SLayout} {vals : String → Option Val} {f : String} {o : Nat}
    {off : Int64} {a : BitVec 32} {res : Val} {d : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty))
    (hlty : lty.unqual = cty.unqual) (hsk : scalarKind? cty = some (.int .u32))
    (hnc : lty.isConst = false)
    (hv : vals f = some (.int .u32 a))
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hty : applyBinary cfg prog.tags m .add (.int .u32 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u32 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hres : (incDecIsPre op = true ∧ res = .int .u32 (a + BitVec.ofInt 32 d)) ∨
      (incDecIsPre op = false ∧ res = .int .u32 a))
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L
        (setFld vals f (some (.int .u32 (a + BitVec.ofInt 32 d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off lty origin) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hd
  have hb : -2147483648 ≤ incDecDelta op ∧ incDecDelta op ≤ 2147483647 := by
    cases op <;> (simp only [incDecDelta]; omega)
  exact SafeN.cell_inc_dec hoff hS hi hc hlty hsk hnc hv hmods (applyBinary_u32_addi hty hb) rfl
    hres hk

/-- `++` / `--` on an `unsigned long` member: it wraps. -/
theorem SafeN.cell_u64_inc_dec {n : Nat} {origin : Option PtrOrigin} {b : BlockId} {lty cty : CTy} {kd : AllocKind}
    {op : IncDecOp} {L : SLayout} {vals : String → Option Val} {f : String} {o : Nat}
    {off : Int64} {a : BitVec 64} {res : Val} {d : Int} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int))
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty))
    (hlty : lty.unqual = cty.unqual) (hsk : scalarKind? cty = some (.int .u64))
    (hnc : lty.isConst = false)
    (hv : vals f = some (.int .u64 a))
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hty : applyBinary cfg prog.tags m .add (.int .u64 a) lty (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) =
      evalIntBinary .add (.int .u64 a) (.int .i32 (BitVec.ofInt 32 d)))
    (hres : (incDecIsPre op = true ∧ res = .int .u64 (a + BitVec.ofInt 64 d)) ∨
      (incDecIsPre op = false ∧ res = .int .u64 a))
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L
        (setFld vals f (some (.int .u64 (a + BitVec.ofInt 64 d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b off lty origin) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hd
  have hb : -2147483648 ≤ incDecDelta op ∧ incDecDelta op ≤ 2147483647 := by
    cases op <;> (simp only [incDecDelta]; omega)
  exact SafeN.cell_inc_dec hoff hS hi hc hlty hsk hnc hv hmods (applyBinary_u64_addi hty hb) rfl
    hres hk

/-! ## Rules: a local struct -/

/-- Declare a local struct, uninitialised. -/
theorem SafeN.decl_sobj {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {sty0 : CTy} {L : SLayout} {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hS : St m atoms F)
    (hsz : HasSize prog.tags sty0 L) (hu : d.ty.unqual = sty0.unqual)
    (hok : L.OK = true) (hlt : L.size < ptrDiffLimit)
    (hk : ∀ m1, St m1 (sobj prog.tags .stack m.nextBlock L (fun _ => none) :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env) (m.nextBlock :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hsize := hsz.size' hu
  have halign := hsz.align' hu
  have hsz' : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [hsize]
    have : 1 < ptrDiffLimit := by decide
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := by omega
  refine SafeN.of_localDecl_none hd hsz' hal ?_
  intro base bid m1 hba halloc
  obtain ⟨rfl, hS1⟩ := St.alloc_sobj hsize halign hok hS halloc
  exact hk m1 hS1

end

theorem SafeN.cell_inc_dec_converted {n : Nat} {origin : Option PtrOrigin} {b : BlockId} {lty nty cty : CTy} {kd : AllocKind}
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
      (.running (.expr (.ret (.lval b off lty origin) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  subst hoff
  obtain ⟨m', hwr, hS', _⟩ := St.sobj_write (wty := lty) hS hi hc hsk hlty hnc hstore
  have hrd : readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact ObjIn.read (St.sobj_in hS hi) hc hv
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  cases op <;> simp [incDecIsPre] at hres <;> subst hres <;>
    simp [hmods, hrd, incDecDelta] at hop ⊢ <;> simp [hop, hwr, Option.bind]

end C99.Logic
