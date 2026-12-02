import Libpsl.Proof.Psl.Sep.LoaderEntry

/-!
# Owned `psl_vector_t` Abstraction & Vector Operations (`Libpsl.Proof.Psl.Sep.LoaderVector`)

Provides the separated ownership model for `psl_vector_t`:
- `EntryPtrArr ab cap entries`: owned heap pointer array (`psl_entry_t *entry[cap]`) with exact
  encoded pointer bytes for the `entries.length ≤ cap` live slots.
- `VecShell tags vb entries`: owned `psl_vector_t` header + `EntryPtrArr` with power-of-two
  capacity `ValidCap cap` (`cap = 2^k`, `k ≤ 30`, ensuring `cur ≤ 2^30` and no `i32` overflow).
  Keeping `VecShell` separate from the entry blocks lets `add_punycode_if_needed` read an entry
  while mutating the vector via `vector_add`.
- `OwnedVec tags vb entries`: `VecShell` plus `entries.map (OwnedEntry tags)`, converting directly
  to `VectorRO` and `Libpsl.Contract.vectorReadable`.
- `OwnedVecHeap tags vb entries`: `VecShell` plus `entries.map (fun b => heapBlock b 144)`.

Proves `BodyValid` for:
- `vector_alloc` (`vector_alloc_body`)
- `vector_free` (`vector_free_body`)
- `vector_get` (`vector_get_shell_body`, on read-only `FVecShell` without requiring `EntryRO`)
- `vector_add` (`vector_add_body`, returning `OwnedEntryAny` for the newly copied entry)
- `suffix_merge_duplicates` (`suffix_merge_duplicates_body`)
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

set_option maxRecDepth 2000000
set_option maxHeartbeats 1500000

/-! ## 1. `vectorT` Size/Layout & Generic Helpers -/

theorem vectorT_sizeof (tags : TypeEnv) : sizeofTy tags vectorT = 24 := by
  have h1 : HasSize tags vectorT vecL :=
    hasSize_of_tags 4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl
  exact h1.size

theorem vectorT_alignof (tags : TypeEnv) : alignofTy tags vectorT = 8 := by
  have h1 : HasSize tags vectorT vecL :=
    hasSize_of_tags 4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl
  exact h1.align

theorem hasSize_vecL (tags : TypeEnv) : HasSize tags vectorT vecL :=
  hasSize_of_tags 4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl

theorem vecL_ok : vecL.OK = true := by decide

theorem sobj_nonGlobal {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} (hk : kd ≠ .global) :
    NonGlobalAtom (sobj tags kd b L vals) := by
  intro h hs b' blk' hb
  unfold sobj at hs
  obtain ⟨blk, rfl, _, hkind, _⟩ := hs
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; exact hkind ▸ hk
  · simp [PMem.single, hEq] at hb

theorem heapBlock_nonGlobal {b : BlockId} {sz : Nat} : NonGlobalAtom (heapBlock b sz) := by
  rintro h ⟨blk, rfl, hkind, _⟩ b' blk' hb
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; rw [hkind]; decide
  · simp [PMem.single, hEq] at hb

theorem sepList_append_iff {xs ys : List HProp} {h : PMem} :
    sepList (xs ++ ys) h ↔ sep (sepList xs) (sepList ys) h := by
  induction xs generalizing h with
  | nil =>
    simp only [List.nil_append, sepList]
    exact ⟨fun hy => ⟨PMem.empty, h, PMem.disj_empty_left h, (PMem.union_empty_left h).symm, rfl, hy⟩,
      fun ⟨h1, h2, _, heq, h1e, h2y⟩ => by rw [heq, h1e, PMem.union_empty_left]; exact h2y⟩
  | cons a rest ih =>
    simp only [List.cons_append, sepList]
    constructor
    · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
      obtain ⟨h2a, h2b, hd2, rfl, hxs, hys⟩ := ih.mp hrest
      have hd1a : PMem.Disj h1 h2a := fun b => by
        rcases hd b with h' | h'
        · exact .inl h'
        · rw [PMem.union_none] at h'; exact .inr h'.1
      have hd12b : PMem.Disj (PMem.union h1 h2a) h2b := fun b => by
        rcases hd2 b with h' | h'
        · rcases hd b with h1n | h2n
          · rw [PMem.union_none]; exact .inl ⟨h1n, h'⟩
          · rw [PMem.union_none] at h2n; exact .inr h2n.2
        · exact .inr h'
      exact ⟨PMem.union h1 h2a, h2b, hd12b, (PMem.union_assoc h1 h2a h2b).symm,
        ⟨h1, h2a, hd1a, rfl, ha, hxs⟩, hys⟩
    · rintro ⟨h12, h3, hd123, rfl, ⟨h1, h2, hd12, rfl, ha, hxs⟩, hys⟩
      have hd23 : PMem.Disj h2 h3 := fun b => by
        rcases hd123 b with h' | h'
        · rw [PMem.union_none] at h'; exact .inl h'.2
        · exact .inr h'
      have hd1_23 : PMem.Disj h1 (PMem.union h2 h3) := fun b => by
        rcases hd12 b with h' | h'
        · exact .inl h'
        · rcases hd123 b with h12n | h3n
          · rw [PMem.union_none] at h12n; exact .inl h12n.1
          · rw [PMem.union_none]; exact .inr ⟨h', h3n⟩
      exact ⟨h1, PMem.union h2 h3, hd1_23, PMem.union_assoc h1 h2 h3, ha,
        ih.mpr ⟨h2, h3, hd23, rfl, hxs, hys⟩⟩

theorem sepList_map_imp {α : Type} {f g : α → HProp} (himp : ∀ a h, f a h → g a h)
    {xs : List α} {h : PMem} (hl : sepList (xs.map f) h) : sepList (xs.map g) h := by
  induction xs generalizing h with
  | nil => exact hl
  | cons a rest ih =>
    obtain ⟨h1, h2, hd, rfl, ha, hrest⟩ := hl
    exact ⟨h1, h2, hd, rfl, himp a h1 ha, ih hrest⟩

theorem sepList_map_nonGlobal {α : Type} {f : α → HProp} (hng : ∀ a, NonGlobalAtom (f a))
    (xs : List α) : NonGlobalAtom (sepList (xs.map f)) := by
  intro h hl
  induction xs generalizing h with
  | nil =>
    have : h = PMem.empty := hl
    subst this; intro _ _ hb; cases hb
  | cons a rest ih =>
    obtain ⟨h1, h2, _, rfl, ha, hrest⟩ := hl
    intro b blk hb
    rcases PMem.union_some.mp hb with hb1 | ⟨_, hb2⟩
    · exact hng a h1 ha b blk hb1
    · exact ih h2 hrest b blk hb2

theorem sepList_map_mem_block {α : Type} {f : α → HProp} {bOf : α → BlockId}
    (hb : ∀ a, IsBlock (bOf a) (f a)) {xs : List α} {h : PMem}
    (hl : sepList (xs.map f) h) {a : α} (ha : a ∈ xs) :
    ∃ blk, h (bOf a) = some blk ∧ f a (PMem.single (bOf a) blk) := by
  induction xs generalizing h with
  | nil => cases ha
  | cons x rest ih =>
    obtain ⟨h1, h2, hd, rfl, hx, hrest⟩ := hl
    rcases List.mem_cons.mp ha with rfl | hmem
    · obtain ⟨blk, rfl⟩ := hb a h1 hx
      exact ⟨blk, PMem.union_some.mpr (.inl (PMem.single_self _ _)), hx⟩
    · obtain ⟨blk, h2b, hfa⟩ := ih hrest hmem
      have h1n : h1 (bOf a) = none := by
        rcases hd (bOf a) with h' | h'
        · exact h'
        · rw [h2b] at h'; cases h'
      exact ⟨blk, PMem.union_some.mpr (.inr ⟨h1n, h2b⟩), hfa⟩

theorem sepList_map_nodup {f : BlockId → HProp} (hb : ∀ b, IsBlock b (f b))
    {bs : List BlockId} {h : PMem} (hl : sepList (bs.map f) h) : bs.Nodup := by
  induction bs generalizing h with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    obtain ⟨h1, h2, hd, rfl, hfb, hrest⟩ := hl
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    obtain ⟨blk1, rfl⟩ := hb b h1 hfb
    obtain ⟨blk2, h2b, _⟩ := sepList_map_mem_block (bOf := id) hb hrest hmem
    dsimp only [id] at h2b
    rcases hd b with h' | h'
    · simp [PMem.single] at h'
    · rw [h2b] at h'; cases h'

theorem nodup_getElem_ne {α : Type} {xs : List α} (h : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hlt : j < i) : xs[j]'hj ≠ xs[i]'hi := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x rest ih =>
    obtain ⟨hnotmem, hrest⟩ := List.nodup_cons.mp h
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i' =>
        intro hEq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact hnotmem (hEq ▸ List.getElem_mem (by simp at hi; omega))
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        exact ih hrest (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem tableValid_of_sub {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {Γ1 Γ2 : SpecTable} {n : Nat}
    (hsub : ∀ f S, Γ1 f = some S → Γ2 f = some S)
    (h2 : TableValid prog cfg ext G Γ2 n) : TableValid prog cfg ext G Γ1 n :=
  fun f S h => h2 f S (hsub f S h)

theorem St.flat_tail_cons {m : Mem} {atoms rest : List HProp} {a : HProp} {F : PMem} {i : Nat}
    (hi : nth? atoms i = some (sepList (a :: rest))) (hS : St m atoms F) :
    St m (removeAt atoms i ++ [a, sepList rest]) F := by
  obtain ⟨h1, h2, ⟨ha, hr, hd1, rfl, hA, hR⟩, hrest, hd, hH⟩ := hS.focus hi
  have hcons : sepList [a, sepList rest] (PMem.union ha hr) :=
    ⟨ha, hr, hd1, rfl, hA, by simpa [sepList, sep_emp_right] using hR⟩
  exact ⟨PMem.union h2 (PMem.union ha hr),
    sepList_append_iff.mpr ⟨h2, PMem.union ha hr, hd.symm, rfl, hrest, hcons⟩,
    by rw [PMem.union_comm hd.symm]; exact hH⟩

theorem St.drop_nth_nil {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    (hi : nth? atoms i = some (sepList [])) (hS : St m atoms F) :
    St m (removeAt atoms i) F := by
  obtain ⟨h1, h2, hnil, hrest, _, hH⟩ := hS.focus hi
  have h1e : h1 = PMem.empty := hnil
  rw [h1e, PMem.union_empty_left] at hH
  exact ⟨h2, hrest, hH⟩

/-! ## 2. Power-of-Two Capacity & `EntryPtrArr` -/

/-- Power-of-two capacity bounded by `2^30` (`1073741824`), matching `vector_alloc(8192, ...)`
and `vector_add`'s doubling guard `v->max > 2147483647 / 2`. -/
def ValidCap (cap : Nat) : Prop :=
  ∃ k : Nat, cap = 2 ^ k ∧ k ≤ 30

theorem ValidCap.pos {cap : Nat} (h : ValidCap cap) : 0 < cap := by
  obtain ⟨k, rfl, _⟩ := h; exact Nat.two_pow_pos k

theorem ValidCap.le_max {cap : Nat} (h : ValidCap cap) : cap ≤ 1073741824 := by
  obtain ⟨k, rfl, hk⟩ := h
  have : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
  omega

theorem ValidCap.double_of_le {cap : Nat} (h : ValidCap cap) (hle : cap ≤ 1073741823) :
    ValidCap (cap * 2) := by
  obtain ⟨k, rfl, hk⟩ := h
  have hklt : k < 30 := Nat.lt_of_le_of_ne hk (fun hEq => by subst hEq; omega)
  exact ⟨k + 1, by rw [Nat.pow_succ], by omega⟩

theorem ValidCap.init8192 : ValidCap 8192 := ⟨13, rfl, by omega⟩

/-- Byte-level predicate for a heap `psl_entry_t *entry[cap]` array whose first `entries.length`
slots encode `.ptr entries[i] 0`. -/
structure EntryPtrArrBlk (cap : Nat) (entries : List BlockId) (blk : Block) : Prop where
  size : blk.size = cap * 8
  align : blk.baseAddr.toNat % 8 = 0
  lenLe : entries.length ≤ cap
  slotBytes : ∀ (i : Nat) (hi : i < entries.length) (k : Nat) (hk : k < 8),
    blk.bytes (i * 8 + k) = (Mem.encodePtr (entries[i]'hi) 0)[k]'(by simp [Mem.encodePtr]; omega)

/-- Owned heap `psl_entry_t *` array at block `ab` with capacity `cap` and live `entries`. -/
def EntryPtrArr (ab : BlockId) (cap : Nat) (entries : List BlockId) : HProp := fun h =>
  ∃ blk, h = PMem.single ab blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧ EntryPtrArrBlk cap entries blk

theorem isBlock_entryPtrArr {ab : BlockId} {cap : Nat} {entries : List BlockId} :
    IsBlock ab (EntryPtrArr ab cap entries) := by
  rintro h ⟨blk, rfl, _⟩; exact ⟨blk, rfl⟩

theorem entryPtrArr_nonGlobal {ab : BlockId} {cap : Nat} {entries : List BlockId} :
    NonGlobalAtom (EntryPtrArr ab cap entries) := by
  rintro h ⟨blk, rfl, hkind, _⟩ b' blk' hb
  by_cases hEq : b' = ab
  · subst hEq; rw [PMem.single_self] at hb; cases hb; rw [hkind]; decide
  · simp [PMem.single, hEq] at hb

theorem EntryPtrArr.toHeapBlock {ab : BlockId} {cap : Nat} {entries : List BlockId} {h : PMem}
    (ha : EntryPtrArr ab cap entries h) : heapBlock ab (cap * 8) h := by
  obtain ⟨blk, rfl, hkind, hperm, hblk⟩ := ha
  exact ⟨blk, rfl, hkind, hperm, hblk.size⟩

theorem EntryPtrArr.toRawBlk {ab : BlockId} {cap : Nat} {entries : List BlockId} {h : PMem}
    (ha : EntryPtrArr ab cap entries h) :
    ∃ blk, rawBlk .heap ab blk h ∧ EntryPtrArrBlk cap entries blk := by
  obtain ⟨blk, rfl, hkind, hperm, hblk⟩ := ha
  exact ⟨blk, ⟨rfl, hkind, hperm⟩, hblk⟩

theorem mblock.toEntryPtrArr_nil {ab : BlockId} {cap : Nat} {h : PMem}
    (hm : mblock ab (cap * 8) h) : EntryPtrArr ab cap [] h := by
  unfold mblock at hm
  obtain ⟨blk, rfl, hkind, hperm, hsz, hba⟩ := hm
  exact ⟨blk, rfl, hkind, hperm, hsz, by omega, Nat.zero_le cap, fun _ hi => by cases hi⟩

theorem EntryPtrArrBlk.of_realloc {cap cap' : Nat} {entries : List BlockId} {blk blk' : Block}
    (h1 : EntryPtrArrBlk cap entries blk) (hle : cap ≤ cap')
    (hsz' : blk'.size = cap' * 8) (hal' : blk'.baseAddr.toNat % 16 = 0)
    (hcopy : ∀ i, i < min blk.size blk'.size → blk'.bytes i = blk.bytes i) :
    EntryPtrArrBlk cap' entries blk' where
  size := hsz'
  align := by omega
  lenLe := Nat.le_trans h1.lenLe hle
  slotBytes := fun i hi k hk => by
    have hlt : i * 8 + k < min blk.size blk'.size := by
      have := h1.size; have := h1.lenLe; omega
    rw [hcopy _ hlt]
    exact h1.slotBytes i hi k hk

theorem readVal_ptr_slot_of_bytes {tags : TypeEnv} {m : Mem} {ab eb : BlockId} {blk : Block}
    {i : Nat} (hm : m.blocks ab = some blk)
    (hfit : (i + 1) * 8 ≤ blk.size) (hal : blk.baseAddr.toNat % 8 = 0)
    (hbytes : ∀ k (hk : k < 8),
      blk.bytes (i * 8 + k) = (Mem.encodePtr eb 0)[k]'(by simp [Mem.encodePtr]; omega)) :
    readVal tags m ab (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) = some (.ptr eb 0) := by
  have hto : (Int64.ofInt ((i : Int) * 8)).toInt = (i : Int) * 8 :=
    ofInt_off_toInt (by omega) (by omega) blk.sizeLt
  have htoNat : (Int64.ofInt ((i : Int) * 8)).toInt.toNat = i * 8 := by rw [hto]; omega
  have hin : Mem.inBounds blk (Int64.ofInt ((i : Int) * 8)) 8 = true := by
    rw [inBounds_iff, hto]; omega
  have hal8 : Mem.isAligned blk (Int64.ofInt ((i : Int) * 8)) 8 = true := by
    rw [isAligned_iff, hto]; exact ⟨by omega, by decide, by omega⟩
  have hencLen : (Mem.encodePtr eb 0).length = 8 := by simp [Mem.encodePtr]
  have hrb : m.readBytes ab (Int64.ofInt ((i : Int) * 8)) 8 = some (Mem.encodePtr eb 0) := by
    rw [readBytes_of_bounds hm hin]
    congr 1
    apply List.ext_getElem
    · simp [hencLen]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, htoNat]
      have hk8 : k < 8 := by simpa [hencLen] using hk2
      exact hbytes k hk8
  unfold readVal
  simp only [CTy.unqual, hm, hal8, hrb, decodePtr_encodePtr, guard_true, bind, Option.bind, pure, Pure.pure]

theorem EntryPtrArrBlk.readVal_slot {tags : TypeEnv} {m : Mem} {ab : BlockId} {cap : Nat}
    {entries : List BlockId} {blk : Block}
    (ha : EntryPtrArrBlk cap entries blk) (hm : m.blocks ab = some blk)
    {i : Nat} (hi : i < entries.length) :
    readVal tags m ab (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) =
      some (.ptr (entries[i]'hi) 0) :=
  readVal_ptr_slot_of_bytes hm (by have := ha.size; have := ha.lenLe; omega) ha.align
    (ha.slotBytes i hi)

theorem writeVal_ptr_slot {m : Mem} {ab eb : BlockId} {blk : Block} {i : Nat}
    (hm : m.blocks ab = some blk) (hperm : blk.perm = .rw)
    (hfit : (i + 1) * 8 ≤ blk.size) (hal : blk.baseAddr.toNat % 8 = 0) :
    ∃ m' blk', writeVal m ab (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) (.ptr eb 0) = some m' ∧
      m'.blocks ab = some blk' ∧
      blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.perm = .rw ∧
      blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr ∧
      (∀ x, x ≠ ab → m'.blocks x = m.blocks x) ∧
      (∀ k (hk : k < 8),
        blk'.bytes (i * 8 + k) = (Mem.encodePtr eb 0)[k]'(by simp [Mem.encodePtr]; omega)) ∧
      (∀ idx, (idx < i * 8 ∨ (i + 1) * 8 ≤ idx) → blk'.bytes idx = blk.bytes idx) := by
  have hto : (Int64.ofInt ((i : Int) * 8)).toInt = (i : Int) * 8 :=
    ofInt_off_toInt (by omega) (by omega) blk.sizeLt
  have htoNat : (Int64.ofInt ((i : Int) * 8)).toInt.toNat = i * 8 := by rw [hto]; omega
  have hal8 : Mem.isAligned blk (Int64.ofInt ((i : Int) * 8)) 8 = true := by
    rw [isAligned_iff, hto]; exact ⟨by omega, by decide, by omega⟩
  have hencLen : (Mem.encodePtr eb 0).length = 8 := by simp [Mem.encodePtr]
  have hin : Mem.inBounds blk (Int64.ofInt ((i : Int) * 8)) 8 = true := by
    rw [inBounds_iff, hto]; omega
  have hwb : ∃ m', m.writeBytes ab (Int64.ofInt ((i : Int) * 8)) (Mem.encodePtr eb 0) = some m' := by
    unfold Mem.writeBytes; split
    · next h => rw [h] at hm; cases hm
    · next blk0 h =>
      rw [hm] at h; cases h
      simp only [hperm, hencLen, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte,
        Option.some.injEq, exists_eq']
  obtain ⟨m', hwr⟩ := hwb
  have hwv : writeVal m ab (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) (.ptr eb 0) = some m' := by
    unfold writeVal
    simp only [CTy.unqual, CTy.isConst, Bool.not_false, hm, hal8, guard_true, bind, Option.bind, hwr]
  have hb' := writeBytes_blocks_eq hm hwr
  obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks ab = some blk' := ⟨_, hb'⟩
  rw [hbm', Option.some.injEq] at hb'
  subst hb'
  refine ⟨m', _, hwv, hbm', rfl, rfl, hperm, rfl, rfl,
    fun x hne => writeBytes_blocks_ne hwr hne, ?_, ?_⟩
  · intro k hk
    dsimp only
    have hcond : i * 8 ≤ i * 8 + k ∧ i * 8 + k < i * 8 + (Mem.encodePtr eb 0).length := by
      rw [hencLen]; omega
    rw [htoNat]
    simp only [hcond, and_self, ↓reduceIte, show i * 8 + k - i * 8 = k by omega]
    rw [List.getElem?_eq_getElem (by rw [hencLen]; exact hk)]; rfl
  · intro idx hout
    dsimp only
    rw [htoNat, hencLen]
    have hnot : ¬ (i * 8 ≤ idx ∧ idx < i * 8 + 8) := by omega
    simp [hnot]

/-! ## 3. `VecShell`, `FVecShell`, `OwnedVec`, `OwnedVecHeap` & Conversions -/

/-- Canonical scalar field record for an owned `psl_vector_t`. -/
def vecRec (ab : BlockId) (cap cur : Nat) : String → Option Val :=
  recOf [("cmp", .fnPtr "suffix_compare_array"),
         ("entry", .ptr ab 0),
         ("max", .int .i32 (BitVec.ofInt 32 (cap : Int))),
         ("cur", .int .i32 (BitVec.ofInt 32 (cur : Int)))]

/-- Mutable vector shell (`psl_vector_t` header + `psl_entry_t *entry[cap]`), separated from
the `psl_entry_t` blocks themselves so an entry can be read while `vector_add` mutates the vector. -/
def VecShell (tags : TypeEnv) (vb : BlockId) (entries : List BlockId) : HProp := fun h =>
  ∃ (ab : BlockId) (cap : Nat), ValidCap cap ∧ entries.length ≤ cap ∧
    sepList [sobj tags .heap vb vecL (vecRec ab cap entries.length), EntryPtrArr ab cap entries] h

theorem vecShell_nonGlobal {tags : TypeEnv} {vb : BlockId} {entries : List BlockId} :
    NonGlobalAtom (VecShell tags vb entries) := by
  rintro h ⟨ab, cap, _, _, hl⟩ b blk hb
  exact sepList_nonGlobal (show AllNonGlobal [sobj tags .heap vb vecL (vecRec ab cap entries.length),
      EntryPtrArr ab cap entries] from ⟨sobj_nonGlobal (by decide), entryPtrArr_nonGlobal, trivial⟩)
    hl b blk hb

/-- Read-only view of a `VecShell` in a caller's frame `F` (used by `vector_get`). -/
def FVecShell (tags : TypeEnv) (F : PMem) (vb : BlockId) (entries : List BlockId) : Prop :=
  ∃ (ab : BlockId) (cap : Nat), ValidCap cap ∧ entries.length ≤ cap ∧
    FObj tags F vb vecL (vecRec ab cap entries.length) ∧
    ∃ ablk, F ab = some ablk ∧ EntryPtrArrBlk cap entries ablk

theorem FVecShell.mono {tags : TypeEnv} {F F' : PMem} {vb : BlockId} {entries : List BlockId}
    (hv : FVecShell tags F vb entries) (hsub : PMem.Sub F F') :
    FVecShell tags F' vb entries := by
  obtain ⟨ab, cap, hcap, hle, hobj, ablk, hFa, harr⟩ := hv
  exact ⟨ab, cap, hcap, hle, hobj.mono hsub, ablk, hsub ab ablk hFa, harr⟩

theorem vecShell_to_fVecShell {tags : TypeEnv} {atoms : List HProp} {i : Nat}
    {vb : BlockId} {entries : List BlockId} {h F' : PMem}
    (hl : sepList atoms h) (hi : nth? atoms i = some (VecShell tags vb entries))
    (hsub : PMem.Sub h F') : FVecShell tags F' vb entries := by
  obtain ⟨h1, h2, _, rfl, ⟨ab, cap, hcap, hle, hsh⟩, _⟩ := (sepList_nth hi).mp hl
  obtain ⟨hv, ha, hd, rfl, hvS, ha'⟩ := hsh
  unfold sobj at hvS
  obtain ⟨vblk, rfl, _, _, hvobj⟩ := hvS
  have ha'' : EntryPtrArr ab cap entries ha := by simpa [sepList, sep_emp_right] using ha'
  obtain ⟨ablk, rfl, _, _, hablk⟩ := ha''
  have hvbF : F' vb = some vblk :=
    hsub vb vblk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
  have hv_ab : PMem.single vb vblk ab = none := by
    rcases hd ab with h' | h'
    · exact h'
    · simp [PMem.single] at h'
  have habF : F' ab = some ablk :=
    hsub ab ablk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hv_ab, PMem.single_self _ _⟩))))
  exact ⟨ab, cap, hcap, hle, ⟨vblk, hvbF, hvobj⟩, ablk, habF, hablk⟩

/-- Full ownership of a `psl_vector_t` and all its `OwnedEntry` elements. -/
def OwnedVec (tags : TypeEnv) (vb : BlockId) (entries : List BlockId) : HProp := fun h =>
  sepList ([VecShell tags vb entries] ++ entries.map (OwnedEntry tags)) h

theorem ownedVec_nonGlobal {tags : TypeEnv} {vb : BlockId} {entries : List BlockId} :
    NonGlobalAtom (OwnedVec tags vb entries) := by
  intro h hl
  obtain ⟨h1, h2, _, rfl, hsh, hent⟩ := sepList_append_iff.mp hl
  have hsh' : VecShell tags vb entries h1 := by simpa [sepList, sep_emp_right] using hsh
  intro b blk hb
  rcases PMem.union_some.mp hb with hb1 | ⟨_, hb2⟩
  · exact vecShell_nonGlobal h1 hsh' b blk hb1
  · exact sepList_map_nonGlobal (fun _ => ownedEntry_nonGlobal) entries h2 hent b blk hb2

/-- Ownership of a `psl_vector_t` and `heapBlock b 144` for each entry (sufficient for `vector_free`). -/
def OwnedVecHeap (tags : TypeEnv) (vb : BlockId) (entries : List BlockId) : HProp := fun h =>
  sepList ([VecShell tags vb entries] ++ entries.map (fun b => heapBlock b 144)) h

theorem ownedVecHeap_nonGlobal {tags : TypeEnv} {vb : BlockId} {entries : List BlockId} :
    NonGlobalAtom (OwnedVecHeap tags vb entries) := by
  intro h hl
  obtain ⟨h1, h2, _, rfl, hsh, hent⟩ := sepList_append_iff.mp hl
  have hsh' : VecShell tags vb entries h1 := by simpa [sepList, sep_emp_right] using hsh
  intro b blk hb
  rcases PMem.union_some.mp hb with hb1 | ⟨_, hb2⟩
  · exact vecShell_nonGlobal h1 hsh' b blk hb1
  · exact sepList_map_nonGlobal (fun _ => heapBlock_nonGlobal) entries h2 hent b blk hb2

theorem OwnedVec.toOwnedVecHeap {tags : TypeEnv} {vb : BlockId} {entries : List BlockId} {h : PMem}
    (hv : OwnedVec tags vb entries h) : OwnedVecHeap tags vb entries h := by
  obtain ⟨h1, h2, hd, rfl, hsh, hent⟩ := sepList_append_iff.mp hv
  exact sepList_append_iff.mpr ⟨h1, h2, hd, rfl, hsh,
    sepList_map_imp (fun _ _ he => he.toHeapBlock) hent⟩

private theorem isBlock_ownedEntry {tags : TypeEnv} {b : BlockId} :
    IsBlock b (OwnedEntry tags b) := by
  rintro h ⟨_, blk, rfl, _⟩; exact ⟨blk, rfl⟩

/-- Convert an `OwnedVec` contained in `F` to `VectorRO` (for queries / `lookup_suffix`). -/
theorem OwnedVec.toVectorRO {tags : TypeEnv} {vb : BlockId} {entries : List BlockId} {h F : PMem}
    (hv : OwnedVec tags vb entries h) (hsub : PMem.Sub h F) : VectorRO tags F vb := by
  obtain ⟨hsh, hent, hd1, rfl, hsh', hent'⟩ := sepList_append_iff.mp hv
  have hsh'' : VecShell tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
  obtain ⟨ab, cap, hcap, hle, hshList⟩ := hsh''
  obtain ⟨hv1, ha1, hd2, rfl, hvS, ha'⟩ := hshList
  unfold sobj at hvS
  obtain ⟨vblk, rfl, _, _, hvobj⟩ := hvS
  have ha'' : EntryPtrArr ab cap entries ha1 := by simpa [sepList, sep_emp_right] using ha'
  obtain ⟨ablk, rfl, _, _, hablk⟩ := ha''
  have hcapMax := hcap.le_max
  have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hvbF : F vb = some vblk :=
    hsub vb vblk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
  have hv_ab : PMem.single vb vblk ab = none := by
    rcases hd2 ab with h' | h'
    · exact h'
    · simp [PMem.single] at h'
  have habF : F ab = some ablk :=
    hsub ab ablk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hv_ab, PMem.single_self _ _⟩))))
  have hal8 : Mem.isAligned ablk 0 8 = true := by
    rw [isAligned_iff]; exact ⟨Int.le_refl 0, by decide, by simpa using hablk.align⟩
  refine ⟨vecRec ab cap entries.length, ab, BitVec.ofInt 32 (cap : Int),
    BitVec.ofInt 32 (entries.length : Int), fun i => entries[i]?.getD 0,
    ⟨vblk, hvbF, hvobj⟩, rfl, rfl, rfl, rfl, by omega, by omega,
    ablk, habF, by rw [hcurToInt, hablk.size]; simp; omega, hal8, ?_⟩
  intro i hi
  have hi' : i < entries.length := by rw [hcurToInt] at hi; simpa using hi
  have hget : entries[i]?.getD 0 = entries[i]'hi' := by
    rw [List.getElem?_eq_getElem hi']; rfl
  dsimp only
  rw [hget]
  constructor
  · intro m' b' hm'
    exact readVal_ptr_slot_of_bytes hm' (by rw [hablk.size]; omega) hablk.align (hablk.slotBytes i hi')
  · obtain ⟨eblk, h2e, ⟨fl, eblk', heq, _, _, ⟨hob⟩⟩⟩ :=
      sepList_map_mem_block (bOf := id) (fun _ => isBlock_ownedEntry) hent'
        (List.getElem_mem hi')
    dsimp only [id] at h2e heq hob
    have h1n : (PMem.union (PMem.single vb vblk) (PMem.single ab ablk)) (entries[i]'hi') = none := by
      rcases hd1 (entries[i]'hi') with h' | h'
      · exact h'
      · rw [h2e] at h'; cases h'
    have hFe : F (entries[i]'hi') = some eblk :=
      hsub _ eblk (PMem.union_some.mpr (.inr ⟨h1n, h2e⟩))
    have heblkEq : eblk = eblk' := by
      have := PMem.single_self (entries[i]'hi') eblk
      rw [heq] at this; rw [PMem.single_self] at this; exact Option.some.inj this.symm
    subst heblkEq
    exact hob.toEntryRO hFe

/-- Convert an `OwnedVec` contained in `m` to `Libpsl.Contract.vectorReadable`. -/
theorem OwnedVec.toContractVectorReadable {tags : TypeEnv} {vb : BlockId} {entries : List BlockId}
    {h : PMem} {m : Mem} (hv : OwnedVec tags vb entries h)
    (hm : ∀ b blk, h b = some blk → m.blocks b = some blk) :
    Libpsl.Contract.vectorReadable tags m (.ptr vb 0) := by
  obtain ⟨hsh, hent, hd1, rfl, hsh', hent'⟩ := sepList_append_iff.mp hv
  have hsh'' : VecShell tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
  obtain ⟨ab, cap, hcap, hle, hshList⟩ := hsh''
  obtain ⟨hv1, ha1, hd2, rfl, hvS, ha'⟩ := hshList
  unfold sobj at hvS
  obtain ⟨vblk, rfl, _, hvk, hvobj⟩ := hvS
  have ha'' : EntryPtrArr ab cap entries ha1 := by simpa [sepList, sep_emp_right] using ha'
  obtain ⟨ablk, rfl, hak, _, hablk⟩ := ha''
  have hcapMax := hcap.le_max
  have hnodup : entries.Nodup := sepList_map_nodup (fun _ => isBlock_ownedEntry) hent'
  have hvb_ne_ab : vb ≠ ab := by
    intro hEq; subst hEq
    rcases hd2 vb with h' | h' <;> simp [PMem.single] at h'
  have hvbM : m.blocks vb = some vblk :=
    hm vb vblk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
  have hv_ab : PMem.single vb vblk ab = none := by
    rcases hd2 ab with h' | h'
    · exact h'
    · simp [PMem.single] at h'
  have habM : m.blocks ab = some ablk :=
    hm ab ablk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hv_ab, PMem.single_self _ _⟩))))
  have hszV : sizeofTy tags Libpsl.Contract.vectorTy = 24 := vectorT_sizeof tags
  have halV : alignofTy tags Libpsl.Contract.vectorTy = 8 := vectorT_alignof tags
  have hszP : sizeofTy tags Libpsl.Contract.entryPtrTy = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
  have halP : alignofTy tags Libpsl.Contract.entryPtrTy = 8 := alignofTy_scalar tags (sk := .ptr) rfl
  have hflV := hasLayout_vecL tags
  have hflCmp : fieldLayout? tags Libpsl.Contract.vectorTy "cmp" = some (0, cmpT) :=
    hflV.field (f := "cmp") (o := 0) (ty := cmpT) rfl
  have hflEnt : fieldLayout? tags Libpsl.Contract.vectorTy "entry" = some (8, .ptr (.ptr entryT)) :=
    hflV.field (f := "entry") (o := 8) (ty := .ptr (.ptr entryT)) rfl
  have hflMax : fieldLayout? tags Libpsl.Contract.vectorTy "max" = some (16, .int .i32) :=
    hflV.field (f := "max") (o := 16) (ty := .int .i32) rfl
  have hflCur : fieldLayout? tags Libpsl.Contract.vectorTy "cur" = some (20, .int .i32) :=
    hflV.field (f := "cur") (o := 20) (ty := .int .i32) rfl
  have hcapToInt : (BitVec.ofInt 32 (cap : Int)).toInt = (cap : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hboundsV : Libpsl.Contract.heapObjectBounds tags m (.ptr vb 0) Libpsl.Contract.vectorTy := by
    refine ⟨vb, vblk, rfl, hvbM, hvk, ?_, ?_⟩
    · rw [inBounds_iff, hszV, Int64.toInt_zero]
      exact ⟨Int.le_refl 0, by have := hvobj.size; dsimp [vecL] at this; omega⟩
    · rw [isAligned_iff, halV]; exact ⟨Int.le_refl 0, by decide, by simpa [vecL] using hvobj.align⟩
  refine ⟨hboundsV, cap, entries.length, .ptr ab 0, vb, ab, rfl, rfl, hvb_ne_ab,
    ?_, ?_, ?_, hle, ?_, ?_, ?_⟩
  · simp only [Libpsl.Contract.field?, hflCmp, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    exact hvobj.read 0 "cmp" cmpT (.fnPtr "suffix_compare_array") rfl rfl m hvbM
  · simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflMax,
      Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    rw [hvobj.read 16 "max" (.int .i32) (.int .i32 (BitVec.ofInt 32 (cap : Int))) rfl rfl m hvbM]
    simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if 0 ≤ (BitVec.ofInt 32 (cap : Int)).toInt then
      some (BitVec.ofInt 32 (cap : Int)).toInt.toNat else none) = some cap
    rw [hcapToInt]; simp
  · simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflCur,
      Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    rw [hvobj.read 20 "cur" (.int .i32) (.int .i32 (BitVec.ofInt 32 (entries.length : Int))) rfl rfl m hvbM]
    simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if 0 ≤ (BitVec.ofInt 32 (entries.length : Int)).toInt then
      some (BitVec.ofInt 32 (entries.length : Int)).toInt.toNat else none) = some entries.length
    rw [hcurToInt]; simp
  · simp only [Libpsl.Contract.field?, hflEnt, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    exact hvobj.read 8 "entry" (.ptr (.ptr entryT)) (.ptr ab 0) rfl rfl m hvbM
  · refine ⟨ablk, habM, hak, ?_, ?_⟩
    · rw [inBounds_iff, hszP, hablk.size]; simp
    · rw [isAligned_iff, halP]; exact ⟨Int.le_refl 0, by decide, by simpa using hablk.align⟩
  · intro i hi
    have hslot : Libpsl.Contract.vectorSlot? tags m (.ptr ab 0) i = some (.ptr (entries[i]'hi) 0) := by
      simp only [Libpsl.Contract.vectorSlot?, hszP, Int64.toInt_zero, Int.zero_add, Int.natCast_mul]
      exact hablk.readVal_slot habM hi
    obtain ⟨eblk, h2e, ⟨fl, eblk', heq, hek, _, ⟨hob⟩⟩⟩ :=
      sepList_map_mem_block (bOf := id) (fun _ => isBlock_ownedEntry) hent' (List.getElem_mem hi)
    dsimp only [id] at h2e heq hob
    have h1n : (PMem.union (PMem.single vb vblk) (PMem.single ab ablk)) (entries[i]'hi) = none := by
      rcases hd1 (entries[i]'hi) with h' | h'
      · exact h'
      · rw [h2e] at h'; cases h'
    have heM : m.blocks (entries[i]'hi) = some eblk :=
      hm _ eblk (PMem.union_some.mpr (.inr ⟨h1n, h2e⟩))
    have heblkEq : eblk = eblk' := by
      have := PMem.single_self (entries[i]'hi) eblk
      rw [heq] at this; rw [PMem.single_self] at this; exact Option.some.inj this.symm
    subst heblkEq
    have hneVb : entries[i]'hi ≠ vb := by
      intro hEq; rw [hEq] at h1n
      rw [PMem.union_none] at h1n; simp [PMem.single] at h1n
    have hneAb : entries[i]'hi ≠ ab := by
      intro hEq; rw [hEq] at h1n
      rw [PMem.union_none] at h1n; simp [PMem.single] at h1n
    refine ⟨.ptr (entries[i]'hi) 0, hslot, hob.toContractEntryReadable heM hek,
      by simp [Libpsl.Contract.blockAtZero?, hneVb],
      by simp [Libpsl.Contract.blockAtZero?, hneAb], ?_⟩
    intro j hj prev hprev
    have hslotJ : Libpsl.Contract.vectorSlot? tags m (.ptr ab 0) j =
        some (.ptr (entries[j]'(Nat.lt_trans hj hi)) 0) := by
      simp only [Libpsl.Contract.vectorSlot?, hszP, Int64.toInt_zero, Int.zero_add, Int.natCast_mul]
      exact hablk.readVal_slot habM (Nat.lt_trans hj hi)
    rw [hslotJ] at hprev; cases hprev
    intro hEq; injection hEq with hbid
    exact nodup_getElem_ne hnodup hi (Nat.lt_trans hj hi) hj hbid

/-- Distinctness of every block inside `OwnedVec` (`vb`, `ab`, and all `entries[i]`) from any
disjoint block `cb` (for closing `Contract.loadedContextValid`). -/
theorem OwnedVec.blocks_ne_of_disj {tags : TypeEnv} {vb cb : BlockId} {entries : List BlockId}
    {h hc : PMem} {cblk : Block} {m : Mem}
    (hv : OwnedVec tags vb entries h) (hdisj : PMem.Disj hc h) (hcBlk : hc cb = some cblk)
    (hm : ∀ b blk, h b = some blk → m.blocks b = some blk) :
    vb ≠ cb ∧
    (∀ entriesV eb,
      Libpsl.Contract.field? tags m (.ptr vb 0) Libpsl.Contract.vectorTy "entry" = some entriesV →
      Libpsl.Contract.blockAtZero? entriesV = some eb → eb ≠ cb) ∧
    (∀ entriesV count i rule rb,
      Libpsl.Contract.natField? tags m (.ptr vb 0) Libpsl.Contract.vectorTy "cur" = some count →
      Libpsl.Contract.field? tags m (.ptr vb 0) Libpsl.Contract.vectorTy "entry" = some entriesV →
      i < count →
      Libpsl.Contract.vectorSlot? tags m entriesV i = some rule →
      Libpsl.Contract.blockAtZero? rule = some rb → rb ≠ cb) := by
  have hcn : h cb = none := by
    rcases hdisj cb with h' | h'
    · rw [hcBlk] at h'; cases h'
    · exact h'
  obtain ⟨hsh, hent, hd1, rfl, hsh', hent'⟩ := sepList_append_iff.mp hv
  have hsh'' : VecShell tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
  obtain ⟨ab, cap, hcap, hle, hshList⟩ := hsh''
  obtain ⟨hv1, ha1, hd2, rfl, hvS, ha'⟩ := hshList
  unfold sobj at hvS
  obtain ⟨vblk, rfl, _, _, hvobj⟩ := hvS
  have ha'' : EntryPtrArr ab cap entries ha1 := by simpa [sepList, sep_emp_right] using ha'
  obtain ⟨ablk, rfl, _, _, hablk⟩ := ha''
  have hcapMax := hcap.le_max
  have hvbM : m.blocks vb = some vblk :=
    hm vb vblk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
  have hv_ab : PMem.single vb vblk ab = none := by
    rcases hd2 ab with h' | h'
    · exact h'
    · simp [PMem.single] at h'
  have habM : m.blocks ab = some ablk :=
    hm ab ablk (PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hv_ab, PMem.single_self _ _⟩))))
  rw [PMem.union_none, PMem.union_none] at hcn
  have hvbNe : vb ≠ cb := by
    intro hEq; subst hEq; simp [PMem.single] at hcn
  have habNe : ab ≠ cb := by
    intro hEq; subst hEq; simp [PMem.single] at hcn
  have hflV := hasLayout_vecL tags
  have hflEnt : fieldLayout? tags Libpsl.Contract.vectorTy "entry" = some (8, .ptr (.ptr entryT)) :=
    hflV.field (f := "entry") (o := 8) (ty := .ptr (.ptr entryT)) rfl
  have hflCur : fieldLayout? tags Libpsl.Contract.vectorTy "cur" = some (20, .int .i32) :=
    hflV.field (f := "cur") (o := 20) (ty := .int .i32) rfl
  have hszP : sizeofTy tags Libpsl.Contract.entryPtrTy = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
  have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hfEnt : Libpsl.Contract.field? tags m (.ptr vb 0) Libpsl.Contract.vectorTy "entry" =
      some (.ptr ab 0) := by
    simp only [Libpsl.Contract.field?, hflEnt, Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    exact hvobj.read 8 "entry" (.ptr (.ptr entryT)) (.ptr ab 0) rfl rfl m hvbM
  have hfCur : Libpsl.Contract.natField? tags m (.ptr vb 0) Libpsl.Contract.vectorTy "cur" =
      some entries.length := by
    simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflCur,
      Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    rw [hvobj.read 20 "cur" (.int .i32) (.int .i32 (BitVec.ofInt 32 (entries.length : Int))) rfl rfl m hvbM]
    simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if 0 ≤ (BitVec.ofInt 32 (entries.length : Int)).toInt then
      some (BitVec.ofInt 32 (entries.length : Int)).toInt.toNat else none) = some entries.length
    rw [hcurToInt]; simp
  refine ⟨hvbNe, ?_, ?_⟩
  · intro entriesV eb hfe hbz
    rw [hfEnt] at hfe; cases hfe
    simp only [Libpsl.Contract.blockAtZero?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hbz
    subst hbz; exact habNe
  · intro entriesV count i rule rb hfc hfe hi hsl hbz
    rw [hfCur] at hfc; cases hfc
    rw [hfEnt] at hfe; cases hfe
    have hslot : Libpsl.Contract.vectorSlot? tags m (.ptr ab 0) i = some (.ptr (entries[i]'hi) 0) := by
      simp only [Libpsl.Contract.vectorSlot?, hszP, Int64.toInt_zero, Int.zero_add, Int.natCast_mul]
      exact hablk.readVal_slot habM hi
    rw [hslot] at hsl; cases hsl
    simp only [Libpsl.Contract.blockAtZero?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hbz
    subst hbz
    intro hEq
    obtain ⟨eblk, h2e, _⟩ :=
      sepList_map_mem_block (bOf := id) (fun _ => isBlock_ownedEntry) hent' (List.getElem_mem hi)
    dsimp only [id] at h2e
    rw [hEq, hcn.2] at h2e; cases h2e

/-! ## 4. Low-Level Stepping Lemmas for `EntryPtrArr` and `MergePtrArr` -/

/-- Dereference a read-only `psl_vector_t **` cell in the frame `F`. -/
theorem SafeN.deref_ptr_vec_frame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {pv : BlockId} {po : Int} {blk : Block} {vv : Val} {pty : CTy}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F pv = some blk)
    (hpty : pty.unqual = .ptr (.ptr vectorT))
    (hrd : ∀ m' : Mem, m'.blocks pv = some blk →
      readVal prog.tags m' pv (Int64.ofInt po) (.ptr vectorT) = some vv)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval vv (CTy.ptr vectorT).decay) fs) ctx [])
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr pv (Int64.ofInt po)) pty) (.derefF .rval :: fs)) ctx [])
        env blks m os k) := by
  have hbm : m.blocks pv = some blk := hS.frame_block hF
  have hrd' := hrd m hbm
  have hstep : stepExprPure prog cfg env m []
      (.ret (.rval (.ptr pv (Int64.ofInt po)) pty) (.derefF .rval :: fs)) =
      some (.ret (.rval vv (CTy.ptr vectorT).decay) fs, m, []) := by
    simp only [stepExprPure, hpty, readPlace, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, hrd', Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Read `ab[idx]` (rvalue) from an owned `EntryPtrArr ab cap entries` at atom index `i`. -/
theorem SafeN.entryPtrArr_index_read {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab : BlockId} {cap : Nat} {entries : List BlockId}
    {ity pty : CTy} {idx : Int} {bv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (EntryPtrArr ab cap entries))
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (hidx : bv.toInt = idx) (h0 : 0 ≤ idx) (hlt : idx.toNat < entries.length)
    (hmods : mods.conflicts ab (Int64.ofInt (idx * 8)) 8 = false)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr (entries[idx.toNat]'hlt) 0) (.ptr entryT)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 bv) ity)
        (.indexIdxF .rval (.ptr ab 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, hablk⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg h0
  have hle : idx * 8 ≤ blk.size := by
    have := hablk.size; have := hablk.lenLe; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr ab 0) (.ptr entryT) idx =
      some (.ptr ab (Int64.ofInt (idx * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT) : Int) : Int) = 8 := by rw [hsz8]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := idx) hbm
      (by rw [hmax]; omega) (by rw [hmax]; omega)
    rw [hmax] at this; exact this
  have hrd : readVal prog.tags m ab (Int64.ofInt (idx * 8)) (.ptr entryT) =
      some (.ptr (entries[idx.toNat]'hlt) 0) := by
    simpa [hcast] using hablk.readVal_slot (tags := prog.tags) hbm hlt
  have hval : valAsInt? (.int .i32 bv) = some (.i32, idx) :=
    congrArg (fun x => some (IntKind.i32, x)) hidx
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .i32 bv) ity) (.indexIdxF .rval (.ptr ab 0) pty :: fs)) =
      some (.ret (.rval (.ptr (entries[idx.toNat]'hlt) 0) (.ptr entryT)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hval, hadd, readPlace, CTy.unqual, CTy.decay, hsz8,
      hmods, Bool.not_false, guard_true, hrd, Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Compute `&ab[idx]` (lvalue) on an owned `EntryPtrArr ab cap entries` when `0 ≤ idx < cap`. -/
theorem SafeN.entryPtrArr_index_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab : BlockId} {cap : Nat} {entries : List BlockId}
    {ity pty : CTy} {idx : Int} {bv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (EntryPtrArr ab cap entries))
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (hidx : bv.toInt = idx) (h0 : 0 ≤ idx) (hlt : idx < cap)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval ab (Int64.ofInt (idx * 8)) (.ptr entryT)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 bv) ity)
        (.indexIdxF .lval (.ptr ab 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, hablk⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr ab 0) (.ptr entryT) idx =
      some (.ptr ab (Int64.ofInt (idx * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT) : Int) : Int) = 8 := by rw [hsz8]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := idx) hbm
      (by rw [hmax]; omega) (by rw [hmax, hablk.size]; omega)
    rw [hmax] at this; exact this
  have hval : valAsInt? (.int .i32 bv) = some (.i32, idx) :=
    congrArg (fun x => some (IntKind.i32, x)) hidx
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .i32 bv) ity) (.indexIdxF .lval (.ptr ab 0) pty :: fs)) =
      some (.ret (.lval ab (Int64.ofInt (idx * 8)) (.ptr entryT)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hval, hadd, readPlace, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Append-assign `ab[entries.length] = .ptr bNew 0` on `EntryPtrArr ab cap entries` when
`entries.length < cap`. -/
theorem SafeN.entryPtrArr_assign_append {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab bNew : BlockId} {cap : Nat} {entries : List BlockId}
    {vty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (EntryPtrArr ab cap entries))
    (hlt : entries.length < cap)
    (hmods : mods.conflicts ab (Int64.ofInt ((entries.length : Int) * 8)) 8 = false)
    (hk : ∀ m', St m' (replaceAt atoms i (EntryPtrArr ab cap (entries ++ [bNew]))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bNew 0) (.ptr entryT)) fs) ctx
          (⟨ab, Int64.ofInt ((entries.length : Int) * 8), 8⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bNew 0) vty)
        (.assignRhsF .eq ab (Int64.ofInt ((entries.length : Int) * 8)) (.ptr entryT) :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨_, h2, ⟨blk, rfl, hkind, hperm, hablk⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, hnew, hold⟩ :=
    writeVal_ptr_slot (eb := bNew) (i := entries.length) hbm hperm
      (by rw [hablk.size]; omega) hablk.align
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hcast : castVal m (.ptr entryT) (.ptr bNew 0) = some (.ptr bNew 0) := by
    simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  have hwp : writePlace prog.tags m ab (Int64.ofInt ((entries.length : Int) * 8)) (.ptr entryT)
      (.rval (.ptr bNew 0) vty) = some (.rval (.ptr bNew 0) (.ptr entryT), m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr bNew 0) vty)
        (.assignRhsF .eq ab (Int64.ofInt ((entries.length : Int) * 8)) (.ptr entryT) :: fs)) =
      some (.ret (.rval (.ptr bNew 0) (.ptr entryT)) fs, m',
        ⟨ab, Int64.ofInt ((entries.length : Int) * 8), 8⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz8, hmods, Bool.not_false, guard_true, hwp,
      bind, Option.bind, pure, Pure.pure]
  have hA' : EntryPtrArr ab cap (entries ++ [bNew]) (PMem.single ab blk') := by
    refine ⟨blk', rfl, hkind' ▸ hkind, hperm', hsz' ▸ hablk.size, hba' ▸ hablk.align,
      by simp; omega, ?_⟩
    intro j hj k hk
    by_cases hltj : j < entries.length
    · rw [List.getElem_append_left hltj]
      rw [hold (j * 8 + k) (.inl (by omega))]
      exact hablk.slotBytes j hltj k hk
    · have hjEq : j = entries.length := by simp at hj; omega
      subst hjEq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hnew k hk
  exact SafeN.of_exprPure hstep
    (hk m' (St.of_replace_single hi hrest hd hH hother hbm' hA'))

/-- Loop-invariant pointer array during `suffix_merge_duplicates`: slots `0 .. kept.length - 1`
hold `kept`, slots `it .. it + rem.length - 1` hold `rem`, and slots in between are dead. -/
structure MergePtrArrBlk (cap : Nat) (kept : List BlockId) (it : Nat) (rem : List BlockId)
    (blk : Block) : Prop where
  size : blk.size = cap * 8
  align : blk.baseAddr.toNat % 8 = 0
  keptLe : kept.length ≤ it
  endLe : it + rem.length ≤ cap
  keptBytes : ∀ (i : Nat) (hi : i < kept.length) (k : Nat) (hk : k < 8),
    blk.bytes (i * 8 + k) = (Mem.encodePtr (kept[i]'hi) 0)[k]'(by simp [Mem.encodePtr]; omega)
  remBytes : ∀ (j : Nat) (hj : j < rem.length) (k : Nat) (hk : k < 8),
    blk.bytes ((it + j) * 8 + k) = (Mem.encodePtr (rem[j]'hj) 0)[k]'(by simp [Mem.encodePtr]; omega)

def MergePtrArr (ab : BlockId) (cap : Nat) (kept : List BlockId) (it : Nat) (rem : List BlockId) :
    HProp := fun h =>
  ∃ blk, h = PMem.single ab blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
    MergePtrArrBlk cap kept it rem blk

theorem isBlock_mergePtrArr {ab : BlockId} {cap it : Nat} {kept rem : List BlockId} :
    IsBlock ab (MergePtrArr ab cap kept it rem) := by
  rintro h ⟨blk, rfl, _⟩; exact ⟨blk, rfl⟩

theorem EntryPtrArr.toMergePtrArr {ab : BlockId} {cap : Nat} {b0 : BlockId} {rem : List BlockId}
    {h : PMem} (ha : EntryPtrArr ab cap (b0 :: rem) h) :
    MergePtrArr ab cap [b0] 1 rem h := by
  obtain ⟨blk, rfl, hkind, hperm, hblk⟩ := ha
  refine ⟨blk, rfl, hkind, hperm, hblk.size, hblk.align, Nat.le_refl 1,
    by have := hblk.lenLe; simp at this; omega, ?_, ?_⟩
  · intro i hi k hk
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact hblk.slotBytes 0 (by simp) k hk
  · intro j hj k hk
    have hlt : 1 + j < (b0 :: rem).length := by simp; omega
    have hget : (b0 :: rem)[1 + j]'hlt = rem[j]'hj := by
      simp [Nat.add_comm]
    rw [← hget]
    exact hblk.slotBytes (1 + j) hlt k hk

theorem MergePtrArr.toEntryPtrArr {ab : BlockId} {cap it : Nat} {kept : List BlockId} {h : PMem}
    (hm : MergePtrArr ab cap kept it [] h) : EntryPtrArr ab cap kept h := by
  obtain ⟨blk, rfl, hkind, hperm, hblk⟩ := hm
  exact ⟨blk, rfl, hkind, hperm, hblk.size, hblk.align,
    by have := hblk.keptLe; have := hblk.endLe; simp at this; omega, hblk.keptBytes⟩

theorem MergePtrArr.drop_rem {ab : BlockId} {cap it : Nat} {kept : List BlockId}
    {bNext : BlockId} {remTail : List BlockId} {h : PMem}
    (hm : MergePtrArr ab cap kept it (bNext :: remTail) h) :
    MergePtrArr ab cap kept (it + 1) remTail h := by
  obtain ⟨blk, rfl, hkind, hperm, hblk⟩ := hm
  refine ⟨blk, rfl, hkind, hperm, hblk.size, hblk.align,
    by have := hblk.keptLe; omega, by have := hblk.endLe; simp at this; omega,
    hblk.keptBytes, ?_⟩
  intro j hj k hk
  have hlt : j + 1 < (bNext :: remTail).length := by simp; omega
  have hidx : (it + 1 + j) * 8 + k = (it + (j + 1)) * 8 + k := by omega
  rw [hidx]
  exact hblk.remBytes (j + 1) hlt k hk

/-- Read `ab[idx]` from `MergePtrArr` when `idx` indexes into `kept`. -/
theorem SafeN.mergePtrArr_read_kept {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab : BlockId} {cap it : Nat} {kept rem : List BlockId}
    {ity pty : CTy} {idx : Int} {bv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (MergePtrArr ab cap kept it rem))
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (hidx : bv.toInt = idx) (h0 : 0 ≤ idx) (hlt : idx.toNat < kept.length)
    (hmods : mods.conflicts ab (Int64.ofInt (idx * 8)) 8 = false)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr (kept[idx.toNat]'hlt) 0) (.ptr entryT)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 bv) ity)
        (.indexIdxF .rval (.ptr ab 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, hblk⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg h0
  have hle : idx * 8 ≤ blk.size := by
    have := hblk.size; have := hblk.keptLe; have := hblk.endLe; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr ab 0) (.ptr entryT) idx =
      some (.ptr ab (Int64.ofInt (idx * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT) : Int) : Int) = 8 := by rw [hsz8]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := idx) hbm
      (by rw [hmax]; omega) (by rw [hmax]; omega)
    rw [hmax] at this; exact this
  have hrd : readVal prog.tags m ab (Int64.ofInt (idx * 8)) (.ptr entryT) =
      some (.ptr (kept[idx.toNat]'hlt) 0) := by
    have := readVal_ptr_slot_of_bytes (tags := prog.tags) (i := idx.toNat) hbm
      (by have := hblk.size; have := hblk.keptLe; have := hblk.endLe; omega) hblk.align
      (hblk.keptBytes idx.toNat hlt)
    simpa [hcast] using this
  have hval : valAsInt? (.int .i32 bv) = some (.i32, idx) :=
    congrArg (fun x => some (IntKind.i32, x)) hidx
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .i32 bv) ity) (.indexIdxF .rval (.ptr ab 0) pty :: fs)) =
      some (.ret (.rval (.ptr (kept[idx.toNat]'hlt) 0) (.ptr entryT)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hval, hadd, readPlace, CTy.unqual, CTy.decay, hsz8,
      hmods, Bool.not_false, guard_true, hrd, Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Read `ab[it]` from `MergePtrArr ab cap kept it (bNext :: remTail)`. -/
theorem SafeN.mergePtrArr_read_rem0 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab bNext : BlockId} {cap it : Nat} {kept remTail : List BlockId}
    {ity pty : CTy} {bv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (MergePtrArr ab cap kept it (bNext :: remTail)))
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (hidx : bv.toInt = (it : Int))
    (hmods : mods.conflicts ab (Int64.ofInt ((it : Int) * 8)) 8 = false)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bNext 0) (.ptr entryT)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 bv) ity)
        (.indexIdxF .rval (.ptr ab 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, hblk⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hend : it + 1 ≤ cap := by have := hblk.endLe; simp at this; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr ab 0) (.ptr entryT) (it : Int) =
      some (.ptr ab (Int64.ofInt ((it : Int) * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT) : Int) : Int) = 8 := by rw [hsz8]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := (it : Int)) hbm
      (by rw [hmax]; omega) (by rw [hmax, hblk.size]; omega)
    rw [hmax] at this; exact this
  have hrd : readVal prog.tags m ab (Int64.ofInt ((it : Int) * 8)) (.ptr entryT) =
      some (.ptr bNext 0) :=
    readVal_ptr_slot_of_bytes (tags := prog.tags) (i := it) hbm
      (by rw [hblk.size]; omega) hblk.align (fun k hk => by
        have h0 := hblk.remBytes 0 (by simp) k hk
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        exact h0)
  have hval : valAsInt? (.int .i32 bv) = some (.i32, (it : Int)) :=
    congrArg (fun x => some (IntKind.i32, x)) hidx
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .i32 bv) ity) (.indexIdxF .rval (.ptr ab 0) pty :: fs)) =
      some (.ret (.rval (.ptr bNext 0) (.ptr entryT)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hval, hadd, readPlace, CTy.unqual, CTy.decay, hsz8,
      hmods, Bool.not_false, guard_true, hrd, Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Compute `&ab[idx]` (lvalue) on `MergePtrArr` when `0 ≤ idx < cap`. -/
theorem SafeN.mergePtrArr_index_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab : BlockId} {cap it : Nat} {kept rem : List BlockId}
    {ity pty : CTy} {idx : Int} {bv : BitVec 32} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (MergePtrArr ab cap kept it rem))
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (hidx : bv.toInt = idx) (h0 : 0 ≤ idx) (hlt : idx < cap)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval ab (Int64.ofInt (idx * 8)) (.ptr entryT)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 bv) ity)
        (.indexIdxF .lval (.ptr ab 0) pty :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨_, _, ⟨blk, rfl, _, _, hblk⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr ab 0) (.ptr entryT) idx =
      some (.ptr ab (Int64.ofInt (idx * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT) : Int) : Int) = 8 := by rw [hsz8]; rfl
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := idx) hbm
      (by rw [hmax]; omega) (by rw [hmax, hblk.size]; omega)
    rw [hmax] at this; exact this
  have hval : valAsInt? (.int .i32 bv) = some (.i32, idx) :=
    congrArg (fun x => some (IntKind.i32, x)) hidx
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .i32 bv) ity) (.indexIdxF .lval (.ptr ab 0) pty :: fs)) =
      some (.ret (.lval ab (Int64.ofInt (idx * 8)) (.ptr entryT)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hval, hadd, readPlace, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Assign `ab[kept.length] = .ptr bNext 0` on `MergePtrArr ab cap kept it (bNext :: remTail)`,
advancing to `MergePtrArr ab cap (kept ++ [bNext]) (it + 1) remTail`. -/
theorem SafeN.mergePtrArr_assign_next {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {ab bNext : BlockId} {cap it : Nat} {kept remTail : List BlockId}
    {vty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (MergePtrArr ab cap kept it (bNext :: remTail)))
    (hmods : mods.conflicts ab (Int64.ofInt ((kept.length : Int) * 8)) 8 = false)
    (hk : ∀ m', St m' (replaceAt atoms i (MergePtrArr ab cap (kept ++ [bNext]) (it + 1) remTail)) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bNext 0) (.ptr entryT)) fs) ctx
          (⟨ab, Int64.ofInt ((kept.length : Int) * 8), 8⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bNext 0) vty)
        (.assignRhsF .eq ab (Int64.ofInt ((kept.length : Int) * 8)) (.ptr entryT) :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨_, h2, ⟨blk, rfl, hkind, hperm, hblk⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks ab = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self ab blk)))
  have hkeLe := hblk.keptLe
  have hendLe := hblk.endLe
  have hfit : (kept.length + 1) * 8 ≤ blk.size := by rw [hblk.size]; simp at hendLe; omega
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, hnew, hold⟩ :=
    writeVal_ptr_slot (eb := bNext) (i := kept.length) hbm hperm hfit hblk.align
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hcast : castVal m (.ptr entryT) (.ptr bNext 0) = some (.ptr bNext 0) := by
    simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  have hwp : writePlace prog.tags m ab (Int64.ofInt ((kept.length : Int) * 8)) (.ptr entryT)
      (.rval (.ptr bNext 0) vty) = some (.rval (.ptr bNext 0) (.ptr entryT), m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr bNext 0) vty)
        (.assignRhsF .eq ab (Int64.ofInt ((kept.length : Int) * 8)) (.ptr entryT) :: fs)) =
      some (.ret (.rval (.ptr bNext 0) (.ptr entryT)) fs, m',
        ⟨ab, Int64.ofInt ((kept.length : Int) * 8), 8⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz8, hmods, Bool.not_false, guard_true, hwp,
      bind, Option.bind, pure, Pure.pure]
  have hA' : MergePtrArr ab cap (kept ++ [bNext]) (it + 1) remTail (PMem.single ab blk') := by
    refine ⟨blk', rfl, hkind' ▸ hkind, hperm', hsz' ▸ hblk.size, hba' ▸ hblk.align,
      by simp; omega, by simp at hendLe; omega, ?_, ?_⟩
    · intro j hj k hk
      by_cases hltj : j < kept.length
      · rw [List.getElem_append_left hltj]
        rw [hold (j * 8 + k) (.inl (by omega))]
        exact hblk.keptBytes j hltj k hk
      · have hjEq : j = kept.length := by simp at hj; omega
        subst hjEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        exact hnew k hk
    · intro j hj k hk
      have hge : (kept.length + 1) * 8 ≤ (it + 1 + j) * 8 + k := by omega
      rw [hold _ (.inr hge)]
      have hlt : j + 1 < (bNext :: remTail).length := by simp; omega
      have hidx : (it + 1 + j) * 8 + k = (it + (j + 1)) * 8 + k := by omega
      rw [hidx]
      exact hblk.remBytes (j + 1) hlt k hk
  exact SafeN.of_exprPure hstep
    (hk m' (St.of_replace_single hi hrest hd hH hother hbm' hA'))

/-! ## 5. Vector Function Specifications & Linking Table -/

/-- `vector_alloc(max, suffix_compare_array)`: returns `NULL` or a fresh empty `VecShell`. -/
def vectorAllocSpec (tags : TypeEnv) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [.int .i32, cmpT]
  retTy := .ptr vectorT
  ghost := Nat
  pre := fun g args h =>
    (∃ maxv : BitVec 32, args = [.int .i32 maxv, .fnPtr "suffix_compare_array"] ∧
      ValidCap g ∧ maxv.toInt = (g : Int)) ∧ sepList [] h
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [] h) ∨
    (∃ vb, rv = .ptr vb 0 ∧ sepList [VecShell tags vb []] h)

structure VecFreeG where
  vPtr? : Option (BlockId × Int)
  vec? : Option (BlockId × List BlockId)

/-- `vector_free(v)`: `v` is NULL or points to a frame cell holding NULL or an owned
`OwnedVecHeap`. Consumes the vector and all its entry blocks. -/
def vectorFreeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.ptr vectorT)]
  retTy := .void
  ghost := VecFreeG
  pre := fun g args h =>
    args = [match g.vPtr? with | none => .null | some (pv, po) => .ptr pv (Int64.ofInt po)] ∧
    (match g.vPtr?, g.vec? with
     | some _, some (vb, entries) => sepList [OwnedVecHeap tags vb entries] h
     | _, _ => sepList [] h)
  ro := fun g _ F =>
    match g.vPtr? with
    | none => True
    | some (pv, po) =>
      ∃ blk, F pv = some blk ∧ 0 ≤ po ∧ po + 8 ≤ blk.size ∧
        ∀ m : Mem, m.blocks pv = some blk →
          readVal tags m pv (Int64.ofInt po) (.ptr vectorT) =
            some (match g.vec? with | none => .null | some (vb, _) => .ptr vb 0)
  post := fun _ _ _ h => sepList [] h

/-- `vector_get(v, pos)` on a read-only `FVecShell` (does not require `EntryRO`, so it works
immediately after `vector_add` before `suffixp->label = suffixp->label_buf`). -/
def vectorGetShellSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ vectorT), .int .i32]
  retTy := .ptr entryT
  ghost := BlockId × List BlockId
  pre := fun g args h =>
    (∃ (vv : Val) (pos : BitVec 32), args = [vv, .int .i32 pos] ∧
      (vv = .null ∨ vv = .ptr g.1 0)) ∧ sepList [] h
  ro := fun g args F => args.head? ≠ some .null → FVecShell tags F g.1 g.2
  post := fun g args rv h =>
    ((args.head? = some .null ∧ rv = .null) ∨
     (∃ pos : BitVec 32, args = [.ptr g.1 0, .int .i32 pos] ∧
       (((pos.toInt < 0 ∨ g.2.length ≤ pos.toInt.toNat) ∧ rv = .null) ∨
        (∃ hi : pos.toInt.toNat < g.2.length, 0 ≤ pos.toInt ∧
          rv = .ptr (g.2[pos.toInt.toNat]'hi) 0)))) ∧
    sepList [] h

structure VecAddG where
  vb : BlockId
  entries : List BlockId
  eb : BlockId
  fl : BitVec 8

/-- `vector_add(v, elem)`: copies `elem` into a fresh heap `OwnedEntryAny` and appends it to
`VecShell`, returning either `-1` (unchanged `VecShell`) or `entries.length` (with the new
`OwnedEntryAny` returned separately from `VecShell`). -/
def vectorAddSpec (tags : TypeEnv) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [.ptr vectorT, .ptr (.const_ entryT)]
  retTy := .int .i32
  ghost := VecAddG
  pre := fun g args h =>
    args = [.ptr g.vb 0, .ptr g.eb 0] ∧ sepList [VecShell tags g.vb g.entries] h
  ro := fun g _ F =>
    NoGlobalAt eBlk? F ∧
    ∃ eblk, F g.eb = some eblk ∧ Nonempty (EntryInitBlk tags g.eb true (some g.fl) eblk)
  post := fun g _ rv h =>
    (rv = .int .i32 (BitVec.ofInt 32 (-1)) ∧ sepList [VecShell tags g.vb g.entries] h) ∨
    (∃ bNew, rv = .int .i32 (BitVec.ofInt 32 (g.entries.length : Int)) ∧
      sepList [VecShell tags g.vb (g.entries ++ [bNew]), OwnedEntryAny tags bNew] h)

/-- `suffix_merge_duplicates(v)`: merges adjacent duplicate entries in an owned `OwnedVec`. -/
def suffixMergeDuplicatesSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr vectorT]
  retTy := .void
  ghost := Option (BlockId × List BlockId)
  pre := fun g args h =>
    match g with
    | none => args = [.null] ∧ sepList [] h
    | some (vb, entries) => args = [.ptr vb 0] ∧ sepList [OwnedVec tags vb entries] h
  ro := fun _ _ _ => True
  post := fun g _ _ h =>
    match g with
    | none => sepList [] h
    | some (vb, _) => ∃ entries', sepList [OwnedVec tags vb entries'] h

/-- Callee spec table for the vector-management functions. -/
def vecSpecs (tags : TypeEnv) (eBlk? : Option BlockId) : List (String × FnSpec) := [
  ("calloc", callocZeroSpec eBlk?),
  ("malloc", mallocASpecOpt eBlk?),
  ("realloc", reallocRawSpec eBlk?),
  ("free", freeSpec),
  ("memcpy", memcpyRawSpec),
  ("suffix_compare", suffixCompareSpec tags)
]

def vecΓ (tags : TypeEnv) (eBlk? : Option BlockId) : SpecTable :=
  SpecTable.ofList (vecSpecs tags eBlk?)

def vecCallers : List String :=
  ["vector_alloc", "vector_free", "vector_add", "suffix_merge_duplicates"]

def vecCallees : List String :=
  ["calloc", "malloc", "realloc", "free", "memcpy", "suffix_compare"]

structure VecLinked (prog : Prog) : Prop where
  proto_calloc : prog.fnProtos "calloc" = some (.ptr .void, [sizeT, sizeT], false)
  proto_malloc : prog.fnProtos "malloc" = some (.ptr .void, [sizeT], false)
  proto_realloc : prog.fnProtos "realloc" = some (.ptr .void, [.ptr .void, sizeT], false)
  proto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false)
  proto_memcpy : prog.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeT], false)
  proto_suffix_compare : prog.fnProtos "suffix_compare" =
    some (.int .i32, [.ptr (.const_ entryT), .ptr (.const_ entryT)], false)
  no_enum : ∀ x, x ∈ vecCallees → enumConst? prog.tags x = none
  unbound : ∀ f x, f ∈ vecCallers → x ∈ vecCallees →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-! ## 6. Arithmetic Helpers for Vector Operations -/

private theorem applyBinary_i32_mul_u64 (tags : TypeEnv) (m : Mem) (a : BitVec 32) (b : BitVec 64)
    (ha0 : 0 ≤ a.toInt) :
    applyBinary strictC17 tags m .mul (.int .i32 a) (.int .i32) (.int .u64 b) sizeT =
    some (.int .u64 (BitVec.ofInt 64 (a.toInt * (b.toNat : Int))), .int .u64) := by
  have hua : IntKind.usualArith .i32 .u64 = .u64 := by decide
  have haLt : a.toInt < 2147483648 := by
    have := BitVec.toInt_lt (x := a); omega
  have ha64 : (BitVec.ofInt 64 a.toInt).toNat = a.toInt.toNat := by
    rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
  have hb64 : (BitVec.ofInt 64 (b.toNat : Int)).toNat = b.toNat := by
    have := b.isLt; rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
  have hmul : BitVec.ofInt 64 (((BitVec.ofInt 64 a.toInt).toNat : Int) *
      ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) =
      BitVec.ofInt 64 (a.toInt * (b.toNat : Int)) := by
    rw [ha64, hb64, Int.toNat_of_nonneg ha0]
  unfold applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    evalIntBinary, valAsInt?, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [ofIntExact, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, hmul]

private theorem applyBinary_i32_mul_2 (tags : TypeEnv) (m : Mem) (a : BitVec 32)
    (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt ≤ 1073741823) :
    applyBinary strictC17 tags m .mul (.int .i32 a) (.int .i32)
      (.int .i32 (BitVec.ofInt 32 2)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 (a.toInt * 2)), .int .i32) := by
  have hua : IntKind.usualArith .i32 .i32 = .i32 := by decide
  have h2 : (BitVec.ofInt 32 2).toInt = 2 := by decide
  have hax : (BitVec.ofInt 32 a.toInt).toInt = a.toInt := by
    rw [BitVec.ofInt_toInt]
  have hrng : IntKind.i32.inRange (a.toInt * 2) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]; omega
  unfold applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    evalIntBinary, valAsInt?, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, h2, hax, ofIntExact, hrng]

private theorem applyBinary_i32_add_1 (tags : TypeEnv) (m : Mem) (a : BitVec 32)
    (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt < 2147483647) :
    applyBinary strictC17 tags m .add (.int .i32 a) (.int .i32)
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 (a.toInt + 1)), .int .i32) := by
  have hua : IntKind.usualArith .i32 .i32 = .i32 := by decide
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hax : (BitVec.ofInt 32 a.toInt).toInt = a.toInt := by rw [BitVec.ofInt_toInt]
  have hrng : IntKind.i32.inRange (a.toInt + 1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]; omega
  unfold applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    evalIntBinary, valAsInt?, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, h1, hax, ofIntExact, hrng]

private theorem applyBinary_i32_div_intMax_2 (tags : TypeEnv) (m : Mem) :
    applyBinary strictC17 tags m .div (.int .i32 (BitVec.ofInt 32 2147483647)) (.int .i32)
      (.int .i32 (BitVec.ofInt 32 2)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 1073741823), .int .i32) := by
  have hua : IntKind.usualArith .i32 .i32 = .i32 := by decide
  unfold applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    evalIntBinary, valAsInt?, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  rfl

/-! ## 7. `vector_alloc` Body Proof -/

set_option maxHeartbeats 1000000 in
theorem vector_alloc_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} (hL : VecLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (vecΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "vector_alloc" pslTU_fn_vector_alloc
      (vectorAllocSpec prog.tags eBlk?) := by
  have hfl := hasLayout_vecL prog.tags
  have hp_calloc := hL.proto_calloc
  have hp_malloc := hL.proto_malloc
  have hp_free := hL.proto_free
  have he_calloc := hL.no_enum "calloc" (by simp [vecCallees])
  have he_malloc := hL.no_enum "malloc" (by simp [vecCallees])
  have he_free := hL.no_enum "free" (by simp [vecCallees])
  have hu_calloc := hL.unbound "vector_alloc" "calloc" (by simp [vecCallers]) (by simp [vecCallees])
  have hu_malloc := hL.unbound "vector_alloc" "malloc" (by simp [vecCallers]) (by simp [vecCallees])
  have hu_free := hL.unbound "vector_alloc" "free" (by simp [vecCallers]) (by simp [vecCallees])
  c_intro
  obtain ⟨⟨maxv, rfl, hcap, hmaxEq⟩, hl⟩ := hpre
  have hcapPos := hcap.pos
  have hcapMax := hcap.le_max
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  -- Allocate local `v`, reach `calloc(1, sizeof(psl_vector_t))`
  c_steps
  c_fn_name [0, 1, 2]
  c_steps
  have hszV : sizeofTy prog.tags vectorT = 24 := vectorT_sizeof prog.tags
  have hcalArgs : [ofIntCast .u64 (if IntKind.u64.signed = true then
      (BitVec.ofNat 64 (sizeofTy prog.tags vectorT)).toInt else
      ↑(BitVec.ofNat 64 (sizeofTy prog.tags vectorT)).toNat),
    ofIntCast .u64 (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else
      ↑(BitVec.ofInt 32 1).toNat)].reverse =
      [.int .u64 (BitVec.ofInt 64 1), .int .u64 (BitVec.ofInt 64 24)] := by
    rw [hszV]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, IntKind.signed,
      IntKind.bits, ofIntCast, Bool.false_eq_true, ↓reduceIte]
    rfl
  c_call_lend [] () (fun _ hl => ⟨⟨BitVec.ofInt 64 1, BitVec.ofInt 64 24, hcalArgs, by decide, by decide⟩, hl⟩)
    (fun _ hl2 _ => noGlobalAt_of_sepList hl2 (by c_nonglob) hro)
  obtain ⟨_, hcal, hre⟩ := hS.head_elim
  -- Branch on `calloc` returning NULL or fresh `mblockZero vb 24`
  rcases hcal with ⟨rfl, hl⟩ | ⟨vb, a, b, hargs, rfl, hmbz⟩
  · -- `calloc` returned NULL: `v = NULL; return NULL;`
    replace hS := (hre emp hl).drop_emp (fun _ hh => hh)
    clear hre hl
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  · -- `calloc` succeeded: convert `mblockZero vb 24` into zeroed `sobj`
    have hargs' : [Val.int .u64 (BitVec.ofInt 64 1), Val.int .u64 (BitVec.ofInt 64 24)] =
        [Val.int .u64 a, Val.int .u64 b] := hcalArgs.symm.trans hargs
    injection hargs' with ha hb
    injection ha with _ haEq
    injection hb with hb' _
    injection hb' with _ hbEq
    subst haEq hbEq
    have hsz24 : (BitVec.ofInt 64 1).toNat * (BitVec.ofInt 64 24).toNat = 24 := by decide
    change mblockZero vb ((BitVec.ofInt 64 1).toNat * (BitVec.ofInt 64 24).toNat) _ at hmbz
    rw [hsz24] at hmbz
    have hsobj : sobj prog.tags .heap vb vecL
        (recOf [("cmp", .null), ("entry", .null), ("max", .int .i32 0), ("cur", .int .i32 0)]) _ :=
      hmbz.sobj_zero (by decide) (by decide) vecL_ok (by
        intro o f ty v hc hv
        simp only [SLayout.cellAt, vecL, cellAtList] at hc
        split at hc
        · cases hc; simp [recOf, List.lookup] at hv; subst hv; rfl
        · split at hc
          · cases hc; simp [recOf, List.lookup] at hv; subst hv; rfl
          · split at hc
            · cases hc; simp [recOf, List.lookup] at hv; subst hv; rfl
            · split at hc
              · cases hc; simp [recOf, List.lookup] at hv; subst hv; rfl
              · cases hc)
    replace hS := St.flat_head (hre _ (show sepList [sobj prog.tags .heap vb vecL _] _ by
      simpa [sepList, sep_emp_right] using hsobj))
    clear hre; simp only [List.cons_append, List.nil_append] at hS
    c_steps
    -- Evaluate `v->entry = malloc(max * sizeof(psl_entry_t *))`
    c_fn_name [0, 1, 2, 3]
    c_steps
    c_call_lend [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      (fun _ hl2 _ => noGlobalAt_of_sepList hl2
        (show AllNonGlobal _ from ⟨sobj_nonGlobal (by decide), by c_nonglob⟩) hro)
    obtain ⟨_, hmal, hre⟩ := hS.head_elim
    rcases hmal with ⟨rfl, hl⟩ | ⟨ab, nbv, hargs, rfl, hmb⟩
    · -- `malloc` failed: `v->entry = NULL; free(v); return NULL;`
      replace hS := (hre emp hl).drop_emp (fun _ hh => hh)
      clear hre hl
      c_steps
      c_fn_name [0, 1, 2, 3]
      c_steps
      -- `free(v)` consuming `sobj` at index 0
      c_call [0] () (fun h' hl => by
        obtain ⟨sz, hhb⟩ := sobj_heapBlock (by simpa [sepList, sep_emp_right] using hl)
        exact .inr ⟨vb, sz, rfl, hhb⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    · -- `malloc` succeeded: convert `mblock ab (g * 8)` to `EntryPtrArr ab g []`
      let gN : Nat := g
      have hmalArgs : [Val.int .u64 (BitVec.ofNat 64 (gN * 8))] = [Val.int .u64 nbv] := by
        have hmaxNat : (BitVec.ofInt 64 maxv.toInt).toNat = gN := by
          rw [hmaxEq, BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
        have hptr8 : (BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat = 8 := by decide
        have h1 : BitVec.ofNat 64 (gN * 8) =
            BitVec.ofInt IntKind.u64.bits
              (if IntKind.u64.signed = true then
                (BitVec.ofInt 64
                  (↑(BitVec.ofInt 64 maxv.toInt).toNat *
                    ↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat)).toInt
               else
                ↑(BitVec.ofInt 64
                  (↑(BitVec.ofInt 64 maxv.toInt).toNat *
                    ↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat)).toNat) := by
          rw [hmaxNat, hptr8]
          simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have hmul : (BitVec.ofInt 64 ((gN : Int) * 8)).toNat = gN * 8 := by
            have h8 : ((gN : Int) * 8) = ((gN * 8 : Nat) : Int) := by simp
            rw [h8, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          change (BitVec.ofNat 64 (gN * 8)).toNat = (BitVec.ofInt 64 ((BitVec.ofInt 64 ((gN : Int) * 8)).toNat : Int)).toNat
          rw [hmul, BitVec.ofInt_natCast]
        exact (congrArg (fun x => [Val.int .u64 x]) h1).trans hargs
      injection hmalArgs with hn; injection hn with _ hnEq; subst hnEq
      have hnbvToNat : (BitVec.ofNat 64 (gN * 8)).toNat = gN * 8 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      change mblock ab (BitVec.ofNat 64 (gN * 8)).toNat _ at hmb
      rw [hnbvToNat] at hmb
      have harr : EntryPtrArr ab g [] _ := mblock.toEntryPtrArr_nil hmb
      replace hS := St.flat_head (hre _ (show sepList [EntryPtrArr ab g []] _ by
        simpa [sepList, sep_emp_right] using harr))
      clear hre; simp only [List.cons_append, List.nil_append] at hS
      -- `v->entry = .ptr ab 0; v->max = max; v->cmp = cmp; return v;`
      c_steps
      have hmaxBv : maxv = BitVec.ofInt 32 (gN : Int) := by
        rw [← hmaxEq, BitVec.ofInt_toInt]
      c_exit (fun _ hl => by
        refine .inr ⟨vb, rfl, ?_⟩
        simp only [sepList, sep_emp_right]
        obtain ⟨h1, h2, hd, rfl, hA, hB⟩ := hl
        have hB' : sobj prog.tags .heap vb vecL (vecRec ab g 0) h2 := by
          refine sobj_of_rec (by simpa [sepList, sep_emp_right] using hB) ?_
          simp only [AllSet, setFld, recOf, List.lookup, hmaxBv, gN]
          exact ⟨rfl, rfl, rfl, rfl, trivial⟩
        refine ⟨ab, g, hcap, Nat.zero_le g, ?_⟩
        exact ⟨h2, h1, hd.symm, PMem.union_comm hd, hB', by simpa [sepList, sep_emp_right] using hA⟩)

/-! ## 8. `vector_free` Body Proof -/

private structure VfFreeLoop (entries : List BlockId) where
  idx : Nat
  hidx : idx ≤ entries.length

set_option maxHeartbeats 1200000 in
theorem vector_free_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} (hL : VecLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (vecΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "vector_free" pslTU_fn_vector_free
      (vectorFreeSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  have hp_free := hL.proto_free
  have he_free := hL.no_enum "free" (by simp [vecCallees])
  have hu_free := hL.unbound "vector_free" "free" (by simp [vecCallers]) (by simp [vecCallees])
  c_intro
  obtain ⟨vPtr?, vec?⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  cases vPtr? with
  | none =>
    -- `v == NULL`
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => hl)
  | some p =>
    obtain ⟨pv, po⟩ := p
    obtain ⟨pblk, hFp, hpo0, hpoFit, hrdP⟩ := hro
    cases vec? with
    | none =>
      -- `v != NULL`, `*v == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
      c_steps
      c_exit (fun _ hl => hl)
    | some vb_ent =>
      obtain ⟨vb, entries⟩ := vb_ent
      -- Unpack `OwnedVecHeap` into `[sobj vb, EntryPtrArr ab cap entries, sepList (entries.map heapBlock)]`
      have hl' : sepList [OwnedVecHeap prog.tags vb entries] _ := hl
      obtain ⟨h0, h0e, _, heq0, hOvh, h0emp⟩ := hl'
      have h0eq : h0e = PMem.empty := h0emp
      rw [h0eq, PMem.union_empty_right] at heq0
      obtain ⟨hsh, hent, hd1, heq1, hsh', hent'⟩ := sepList_append_iff.mp hOvh
      have hsh'' : VecShell prog.tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
      obtain ⟨ab, cap, hcap, hlenCap, hshList⟩ := hsh''
      have hcapMax := hcap.le_max
      have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
        ofInt32_toInt_of_range (by omega)
      have hcurNat : (BitVec.ofNat 32 entries.length).toInt = (entries.length : Int) := by
        simpa [BitVec.ofInt_natCast] using hcurToInt
      have hlUnpack : sepList [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
          EntryPtrArr ab cap entries, sepList (entries.map (fun b => heapBlock b 144))] h := by
        rw [heq0, heq1]
        have := sepList_append_iff.mpr ⟨hsh, hent, hd1, rfl, hshList,
          show sepList [sepList (entries.map (fun b => heapBlock b 144))] hent by
            simpa [sepList, sep_emp_right] using hent'⟩
        simpa [List.cons_append, List.nil_append] using this
      refine body_enter (atoms0 := [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
          EntryPtrArr ab cap entries, sepList (entries.map (fun b => heapBlock b 144))])
        rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hlUnpack ?_
      intro m1 hS
      -- `if (v && *v)`
      c_steps
      refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
      c_steps
      -- `if ((*v)->entry)`
      refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
      c_steps
      -- Allocate `int it;` and enter `for (it = 0; it < (*v)->cur; it++)`
      c_to_loop
      c_steps
      rename_i mItA
      let bIt : BlockId := m1.nextBlock
      have h0_32 : (BitVec.ofInt 32 0).toInt = 0 := by decide
      c_loop (fun (a : VfFreeLoop entries) =>
        [slot prog.tags .stack bIt (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (a.idx : Int)))),
         slot prog.tags .stack m.nextBlock (.ptr (.ptr vectorT)) (some (.ptr pv (Int64.ofInt po))),
         sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
         EntryPtrArr ab cap entries,
         sepList ((entries.drop a.idx).map (fun b => heapBlock b 144))])
        ⟨0, Nat.zero_le _⟩
      obtain ⟨idx, hidx⟩ := a
      dsimp only at hS
      have hidxToInt : (BitVec.ofInt 32 (idx : Int)).toInt = (idx : Int) :=
        ofInt32_toInt_of_range (by omega)
      have hidxNat : (BitVec.ofNat 32 idx).toInt = (idx : Int) := by
        simpa [BitVec.ofInt_natCast] using hidxToInt
      -- Loop condition: `it < (*v)->cur`
      c_step_core
      c_steps
      refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
      c_steps
      · -- Body: `idx < entries.length`
        have hlt : idx < entries.length := by omega
        -- Split `entries.drop idx = entries[idx] :: entries.drop (idx + 1)`
        have hdrop : entries.drop idx = (entries[idx]'hlt) :: entries.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop, List.map_cons] at hS
        replace hS := St.flat_tail_cons (i := 4) rfl hS
        dsimp only [removeAt, List.append_cons, List.cons_append, List.nil_append] at hS
        -- `free((*v)->entry[it]);`
        c_steps
        c_fn_name [0, 1, 2, 3, 4, 5]
        c_steps
        refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
        c_steps
        refine SafeN.entryPtrArr_index_read hS (by c_nth) rfl hidxToInt (by omega)
          (by simpa using hlt) rfl ?_
        c_steps
        c_call [4] () (fun h' hl => by
          have hhb : heapBlock (entries[idx]'hlt) 144 h' := by simpa [sepList, sep_emp_right] using hl
          exact .inr ⟨entries[idx]'hlt, 144, by simp only [Int.toNat_natCast, List.reverse_cons,
            List.reverse_nil, List.nil_append], hhb⟩)
        replace hS := hS.drop_emp (fun _ hh => hh)
        -- Loop step: `it++`
        c_steps
        have hidx1 : (BitVec.ofInt 32 (idx : Int)).toInt + 1 = ((idx + 1 : Nat) : Int) := by omega
        simp only [hidx1] at hS
        c_continue ⟨idx + 1, by omega⟩
      · -- Exit loop: `idx == entries.length`, so `entries.drop idx = []`
        have hdropNil : entries.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropNil, List.map_nil] at hS
        replace hS := St.drop_nth_nil (i := 4) rfl hS
        dsimp only [removeAt] at hS
        -- `free((*v)->entry);`
        c_steps
        c_fn_name [0, 1, 2, 3]
        c_steps
        refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
        c_steps
        c_call [3] () (fun h' hl => by
          have ha : EntryPtrArr ab cap entries h' := by simpa [sepList, sep_emp_right] using hl
          exact .inr ⟨ab, cap * 8, rfl, ha.toHeapBlock⟩)
        replace hS := hS.drop_emp (fun _ hh => hh)
        -- Pop `it`, then `free(*v);`
        c_steps
        c_fn_name [0, 1]
        c_steps
        refine SafeN.deref_ptr_vec_frame hS hFp rfl hrdP ?_
        c_steps
        c_call [1] () (fun h' hl => by
          have hs : sobj prog.tags .heap vb vecL (vecRec ab cap entries.length) h' := by
            simpa [sepList, sep_emp_right] using hl
          obtain ⟨sz, hhb⟩ := sobj_heapBlock hs
          exact .inr ⟨vb, sz, rfl, hhb⟩)
        replace hS := hS.drop_emp (fun _ hh => hh)
        c_steps
        c_exit (fun _ hl => hl)

/-! ## 9. `vector_get` Body Proof on `FVecShell` -/

set_option maxHeartbeats 1000000 in
theorem vector_get_shell_body {prog : Prog} {ext : ExtHandler} {G : PMem} (n : Nat) :
    BodyValid prog strictC17 ext G n "vector_get" pslTU_fn_vector_get
      (vectorGetShellSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  c_intro
  obtain ⟨vb, entries⟩ := g
  obtain ⟨⟨vv, pos, rfl, hvv⟩, hl⟩ := hpre
  rcases hvv with rfl | rfl
  · -- `v == NULL`
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · c_exit (fun _ hl => ⟨.inl ⟨rfl, rfl⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨.inl ⟨rfl, rfl⟩, hl⟩)
  · -- `v = .ptr vb 0`
    obtain ⟨ab, cap, hcap, hle, hobj, ablk, hFa, hablk⟩ := hro (by simp)
    dsimp only at hle hobj hablk
    have hcapMax := hcap.le_max
    have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
      ofInt32_toInt_of_range (by omega)
    have hcurNat : (BitVec.ofNat 32 entries.length).toInt = (entries.length : Int) := by
      simpa [BitVec.ofInt_natCast] using hcurToInt
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · -- `pos < 0`
      c_exit (fun _ hl => ⟨.inr ⟨pos, rfl, .inl ⟨.inl (by omega), rfl⟩⟩, hl⟩)
    · -- `pos >= 0`
      c_steps
      · -- `pos >= v->cur`
        c_exit (fun _ hl => ⟨.inr ⟨pos, rfl, .inl ⟨.inr (by dsimp only; omega), rfl⟩⟩, hl⟩)
      · -- `0 ≤ pos < v->cur`: read `v->entry[pos]`
        have hpos0 : 0 ≤ pos.toInt := by omega
        have hposLt : pos.toInt < entries.length := by omega
        have hi : pos.toInt.toNat < entries.length := by omega
        have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
        have harr : ArrBlk prog.tags (.ptr entryT) entries.length ablk := by
          refine ⟨by rw [hsz8, hablk.size]; omega, fun i hi' m' b' hbm' => ?_⟩
          rw [hsz8]
          exact ⟨.ptr (entries[i]'hi') 0,
            readVal_ptr_slot_of_bytes hbm' (by rw [hablk.size]; omega) hablk.align
              (hablk.slotBytes i hi')⟩
        c_steps
        refine SafeN.index_frame_value (hS := hS) (hF := hFa) (harr := harr) (idx := pos.toInt)
          rfl rfl rfl rfl (by omega) (by omega) ?_
        intro v _ hv
        have hbm : m1.blocks ab = some ablk := hS.frame_block hFa
        rw [hsz8] at hv
        have hidx : (pos.toInt.toNat : Int) = pos.toInt := Int.toNat_of_nonneg hpos0
        have heq := hablk.readVal_slot (tags := prog.tags) hbm hi
        rw [hidx] at heq
        change readVal prog.tags m1 ab (Int64.ofInt (pos.toInt * 8)) entryT.ptr = some v at hv
        rw [heq] at hv
        cases hv
        c_steps
        c_exit (fun _ hl => ⟨.inr ⟨pos, rfl, .inr ⟨hi, hpos0, rfl⟩⟩, hl⟩)

/-! ## 10. `vector_add` Body Proof -/

private structure VaJoinState (cur : Nat) where
  ab : BlockId
  cap : Nat
  hcap : ValidCap cap
  hlt : cur < cap

set_option maxHeartbeats 1500000 in
theorem vector_add_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} (hL : VecLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (vecΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "vector_add" pslTU_fn_vector_add
      (vectorAddSpec prog.tags eBlk?) := by
  have hfl := hasLayout_vecL prog.tags
  have hp_malloc := hL.proto_malloc
  have hp_memcpy := hL.proto_memcpy
  have hp_realloc := hL.proto_realloc
  have hp_free := hL.proto_free
  have he_malloc := hL.no_enum "malloc" (by simp [vecCallees])
  have he_memcpy := hL.no_enum "memcpy" (by simp [vecCallees])
  have he_realloc := hL.no_enum "realloc" (by simp [vecCallees])
  have he_free := hL.no_enum "free" (by simp [vecCallees])
  have hu_malloc := hL.unbound "vector_add" "malloc" (by simp [vecCallers]) (by simp [vecCallees])
  have hu_memcpy := hL.unbound "vector_add" "memcpy" (by simp [vecCallers]) (by simp [vecCallees])
  have hu_realloc := hL.unbound "vector_add" "realloc" (by simp [vecCallers]) (by simp [vecCallees])
  have hu_free := hL.unbound "vector_add" "free" (by simp [vecCallers]) (by simp [vecCallees])
  c_intro
  obtain ⟨vb, entries, eb, fl⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨hNoGlob, eblk, hFeb, ⟨heob⟩⟩ := hro
  -- Unpack `VecShell tags vb entries`
  obtain ⟨hsh, h0e, _, heq0, ⟨ab, cap, hcap, hle, hshList⟩, h0emp⟩ := hl
  dsimp only at hle hshList
  have h0eq : h0e = PMem.empty := h0emp
  rw [h0eq, PMem.union_empty_right] at heq0
  have hlUnpack : sepList [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
      EntryPtrArr ab cap entries] _ := heq0 ▸ hshList
  have hcapPos := hcap.pos
  have hcapMax := hcap.le_max
  have hcapToInt : (BitVec.ofInt 32 (cap : Int)).toInt = (cap : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hcapNat : (BitVec.ofNat 32 cap).toInt = (cap : Int) := by
    simpa [BitVec.ofInt_natCast] using hcapToInt
  have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
    ofInt32_toInt_of_range (by omega)
  have hcurNat : (BitVec.ofNat 32 entries.length).toInt = (entries.length : Int) := by
    simpa [BitVec.ofInt_natCast] using hcurToInt
  refine body_enter (atoms0 := [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
      EntryPtrArr ab cap entries]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hlUnpack ?_
  intro m1 hS
  let bV : BlockId := m.nextBlock
  let bElem : BlockId := m.nextBlock + 1
  -- Step past `if (v)` (true) and allocate `void *elemp;`, stopping right at `if (v->cur == v->max && ...)`
  c_to_if
  c_exec_step
  c_to_if
  rename_i mElA
  let bElemp : BlockId := m1.nextBlock
  -- `if (v->cur == v->max && v->max > 2147483647 / 2) return -1;`
  -- Join right before `if (!(elemp = malloc(...)))` so both non-returning paths share the rest.
  c_join_via (fun (_ : Unit) =>
    [slot prog.tags .stack bElemp (.ptr .void) none,
     slot prog.tags .stack bElem (.ptr (.const_ entryT)) (some (.ptr eb 0)),
     slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
     sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
     EntryPtrArr ab cap entries])
    ()
    (fun (_ : PLift (entries.length < cap ∨ (entries.length = cap ∧ cap ≤ 1073741823))) => ())
  · -- Join 1: `a.down : entries.length < cap ∨ (entries.length = cap ∧ cap ≤ 1073741823)`
    have hNotMax := a.down
    clear a
    -- `if (!(elemp = malloc(sizeof(psl_entry_t)))) return -1;`
    c_steps
    c_fn_name [0, 1, 2, 3, 4]
    c_steps
    c_call_lend [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      (fun _ hl2 _ => noGlobalAt_of_sepList hl2
        (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
          slot_nonGlobal (by decide), sobj_nonGlobal (by decide), entryPtrArr_nonGlobal, trivial⟩) hNoGlob)
    obtain ⟨_, hmal, hre⟩ := hS.head_elim
    rcases hmal with ⟨rfl, hl⟩ | ⟨bNew, nbv, hargs, rfl, hmb⟩
    · -- `malloc` returned NULL: `return -1;`
      replace hS := (hre emp hl).drop_emp (fun _ hh => hh)
      clear hre hl
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, by
        simp only [sepList, sep_emp_right]
        exact ⟨ab, cap, hcap, hle, hl⟩⟩)
    · -- `malloc` returned `.ptr bNew 0` with `mblock bNew 144`
      have hszE : sizeofTy prog.tags entryT = 144 := entryT_sizeof prog.tags
      have hmalArgs : [Val.int .u64 (BitVec.ofInt 64 144)] = [Val.int .u64 nbv] := by
        have h1 : [Val.int .u64 (BitVec.ofInt 64 144)] =
            [Val.int .u64 (BitVec.ofInt IntKind.u64.bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 (sizeofTy prog.tags entryT)).toInt
               else ↑(BitVec.ofNat 64 (sizeofTy prog.tags entryT)).toNat))] := by
          rw [hszE]; rfl
        exact h1.trans hargs
      injection hmalArgs with hn; injection hn with _ hnEq; subst hnEq
      have h144 : (BitVec.ofInt 64 144).toNat = 144 := by decide
      change mblock bNew (BitVec.ofInt 64 144).toNat _ at hmb
      rw [h144] at hmb
      obtain ⟨blk0, hraw0, hsz0, hba0⟩ := mblock.toRawBlk hmb
      replace hS := St.flat_head (hre _ (show sepList [rawBlk .heap bNew blk0] _ by
        simpa [sepList, sep_emp_right] using hraw0))
      clear hre; simp only [List.cons_append, List.nil_append] at hS
      c_steps
      -- `memcpy(elemp, elem, sizeof(psl_entry_t));`
      c_fn_name [0, 1, 2, 3, 4, 5]
      c_steps
      c_call [0] (⟨bNew, .heap, blk0, 0, eb, eblk, 0, BitVec.ofInt 64 144⟩ : MemcpyRawG)
        (fun _ hl => ⟨rfl, Int.le_refl 0, by dsimp; rw [hsz0]; omega, Int.le_refl 0,
          by dsimp; rw [heob.size]; omega, hl⟩)
        (fun _ hs => hs eb eblk hFeb)
      obtain ⟨wMem, ⟨_, blk1, hsz1, _, hba1, hbytes1, _, hl⟩, hre⟩ := hS.head_elim
      have hOwnNew : OwnedEntryAny prog.tags bNew wMem := by
        have hraw1 : rawBlk .heap bNew blk1 wMem := by simpa [sepList, sep_emp_right] using hl
        obtain ⟨rfl, hkind1, hperm1⟩ := hraw1
        have hsz1' : blk1.size = 144 := by rw [hsz1]; dsimp; exact hsz0
        have hba1' : blk1.baseAddr.toNat % 8 = 0 := by rw [hba1]; dsimp; omega
        have hby144 : ∀ i, i < 144 → blk1.bytes i = eblk.bytes i := fun i hi => by
          simpa using hbytes1 i (by rw [h144]; exact hi)
        exact ⟨fl, blk1, rfl, hkind1, hperm1, ⟨heob.of_bytes_eq hsz1' hba1' hby144⟩⟩
      replace hS := St.flat_head (hre _ (show sepList [OwnedEntryAny prog.tags bNew] _ by
        simpa [sepList, sep_emp_right] using hOwnNew))
      clear hre hl; simp only [List.cons_append, List.nil_append] at hS
      -- Now reach `if (v->max == v->cur)` and join afterwards with `VaJoinState entries.length`
      c_to_if
      c_join_via (fun (p : BlockId × Nat) =>
        [OwnedEntryAny prog.tags bNew,
         slot prog.tags .stack bElemp (.ptr .void) (some (.ptr bNew 0)),
         slot prog.tags .stack bElem (.ptr (.const_ entryT)) (some (.ptr eb 0)),
         slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
         sobj prog.tags .heap vb vecL (vecRec p.1 p.2 entries.length),
         EntryPtrArr p.1 p.2 entries])
        (ab, cap)
        (fun (a : VaJoinState entries.length) => (a.ab, a.cap))
      · -- Join 2: `entries.length < cap'`, `ValidCap cap'`; execute `v->entry[v->cur++] = elemp; return v->cur - 1;`
        obtain ⟨ab', cap', hcap', hlt'⟩ := a
        dsimp only at hS
        have hcap'Max := hcap'.le_max
        have hcur'ToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
          ofInt32_toInt_of_range (by omega)
        -- Step `v->entry`, then `v->cur++` via `SafeN.cell_inc_dec`
        c_steps
        refine SafeN.cell_inc_dec (o := 20) (sk := .int .i32) rfl hS (by c_nth) rfl rfl rfl rfl rfl rfl
          (applyBinary_i32_add_1 prog.tags _ (BitVec.ofInt 32 (entries.length : Int)) (by omega) (by omega))
          rfl (.inr ⟨rfl, rfl⟩) ?_
        intro mInc hS
        dsimp only [replaceAt] at hS
        -- Step lvalue `v->entry[old_cur]` via `SafeN.entryPtrArr_index_lval`
        refine SafeN.entryPtrArr_index_lval hS (by c_nth) rfl hcur'ToInt (by omega) (by omega) ?_
        -- Read `elemp` with `mods = [⟨vb, 20, 4⟩]` (`vb ≠ bElemp`)
        have hneEl : vb ≠ bElemp := st_block_ne hS (i := 4) (j := 1) rfl rfl
          isBlock_sobj isBlock_slot (by decide)
        have hneAb : vb ≠ ab' := st_block_ne hS (i := 4) (j := 5) rfl rfl
          isBlock_sobj isBlock_entryPtrArr (by decide)
        have hmodsEl : ModSet.conflicts [⟨vb, Int64.ofInt 20, sizeofTy prog.tags (.int .i32)⟩]
            bElemp 0 (sizeofTy prog.tags (.ptr .void)) = false := by
          simp [ModSet.conflicts, beq_false_of_ne hneEl]
        have hmodsAb : ModSet.conflicts [⟨vb, Int64.ofInt 20, sizeofTy prog.tags (.int .i32)⟩]
            ab' (Int64.ofInt ((entries.length : Int) * 8)) 8 = false := by
          simp [ModSet.conflicts, beq_false_of_ne hneAb]
        c_steps
        -- Assign `v->entry[old_cur] = elemp` via `SafeN.entryPtrArr_assign_append`
        refine SafeN.entryPtrArr_assign_append hS (by c_nth) hlt' hmodsAb ?_
        intro mWr hS
        dsimp only [replaceAt] at hS
        -- `return v->cur - 1;`
        c_steps
        · -- Exit with `entries.length` and `[VecShell tags vb (entries ++ [bNew]), OwnedEntryAny tags bNew]`
          have hretEq : BitVec.ofInt 32 ((BitVec.ofInt 32 ((BitVec.ofNat 32 entries.length).toInt + 1)).toInt - 1) =
              BitVec.ofNat 32 entries.length := by
            rw [hcurNat, show ((entries.length : Int) + 1) = (((entries.length + 1 : Nat) : Int)) by simp]
            rw [ofInt32_toInt_of_range (by omega)]
            simp [BitVec.ofInt_natCast]
          c_exit (fun _ hl => .inr ⟨bNew, by rw [hretEq, hcurNat], by
            -- `hl` has `[OwnedEntryAny bNew, sobj vb (setFld ...), EntryPtrArr ab' cap' (entries ++ [bNew])]`
            obtain ⟨ho, hr1, hd1, heq1, hOwn, ⟨hv, ha, hd2, heq2, hSobj, hArr⟩⟩ := hl
            have hSobj' : sobj prog.tags .heap vb vecL (vecRec ab' cap' (entries ++ [bNew]).length) hv := by
              refine sobj_of_rec hSobj ?_
              simp [AllSet, setFld, vecRec, recOf, List.lookup, hcurNat]
            have hShell : VecShell prog.tags vb (entries ++ [bNew]) hr1 :=
              ⟨ab', cap', hcap', by simp; omega, ⟨hv, ha, hd2, heq2, hSobj', hArr⟩⟩
            exact ⟨hr1, ho, hd1.symm, heq1.trans (PMem.union_comm hd1), hShell,
              by simpa [sepList, sep_emp_right] using hOwn⟩⟩)
        · -- `v->cur - 1` signed 32-bit range
          rw [hcur'ToInt, ofInt32_toInt_of_range (by omega), show (BitVec.ofInt 32 1).toInt = 1 by decide]
          omega
      · -- Statement 2: `if (v->max == v->cur)`
        c_steps
        · -- `v->max == v->cur`: must have `cap ≤ 1073741823`
          have hcapLe : cap ≤ 1073741823 := by
            rcases hNotMax with hlt | ⟨_, hle'⟩ <;> omega
          have hcap2 : ValidCap (cap * 2) := hcap.double_of_le hcapLe
          have hcap2Max : cap * 2 ≤ 1073741824 := hcap2.le_max
          -- Unpack `EntryPtrArr ab cap entries` at index 5 into `rawBlk .heap ab ablk`
          obtain ⟨h_a, h_r, h_arr, h_rest, hd_a, hH_a⟩ := hS.focus (i := 5) rfl
          obtain ⟨ablk, hrawA, hablk⟩ := h_arr.toRawBlk
          replace hS := St.of_replace (i := 5) rfl hrawA h_rest hd_a hH_a
          dsimp only [replaceAt] at hS
          -- `void *m = realloc(v->entry, v->max * 2 * sizeof(psl_entry_t *));`
          c_steps
          c_fn_name [0, 1, 2, 3, 4, 5]
          c_steps
          have hreqEq : BitVec.ofNat 64 (cap * 2 * 8) =
              BitVec.ofInt IntKind.u64.bits
                (if IntKind.u64.signed = true then
                  (BitVec.ofInt 64
                    (↑(BitVec.ofInt 64
                        (BitVec.ofInt 32 ((BitVec.ofInt 32 (cap : Int)).toInt * (BitVec.ofInt 32 2).toInt)).toInt).toNat *
                      ↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat)).toInt
                else
                  ↑(BitVec.ofInt 64
                    (↑(BitVec.ofInt 64
                        (BitVec.ofInt 32 ((BitVec.ofInt 32 (cap : Int)).toInt * (BitVec.ofInt 32 2).toInt)).toInt).toNat *
                      ↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat)).toNat) := by
            have h2 : (BitVec.ofInt 32 2).toInt = 2 := by decide
            have hcap2Int : (BitVec.ofInt 32 ((BitVec.ofInt 32 (cap : Int)).toInt * (BitVec.ofInt 32 2).toInt)).toInt =
                ((cap * 2 : Nat) : Int) := by
              rw [hcapToInt, h2, show ((cap : Int) * 2) = ((cap * 2 : Nat) : Int) by simp]
              exact ofInt32_toInt_of_range (by omega)
            have hcap2Nat : (BitVec.ofInt 64 ((cap * 2 : Nat) : Int)).toNat = cap * 2 := by
              rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hptr8 : (BitVec.ofInt 64 ↑(BitVec.ofNat 64 ScalarKind.ptr.bytes).toNat).toNat = 8 := by decide
            rw [hcap2Int, hcap2Nat, hptr8]
            simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            have hmul : (BitVec.ofInt 64 (((cap * 2 : Nat) : Int) * 8)).toNat = cap * 2 * 8 := by
              have h8 : (((cap * 2 : Nat) : Int) * 8) = ((cap * 2 * 8 : Nat) : Int) := by simp
              rw [h8, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            change (BitVec.ofNat 64 (cap * 2 * 8)).toNat =
              (BitVec.ofInt 64 ((BitVec.ofInt 64 (((cap * 2 : Nat) : Int) * 8)).toNat : Int)).toNat
            rw [hmul, BitVec.ofInt_natCast]
          have hreqToNat : (BitVec.ofNat 64 (cap * 2 * 8)).toNat = cap * 2 * 8 := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          c_call_lend [5] (⟨ab, ablk, BitVec.ofNat 64 (cap * 2 * 8)⟩ : ReallocG)
            (fun _ hl => ⟨by exact congrArg (fun x => [Val.ptr ab 0, Val.int .u64 x]) hreqEq.symm, hl⟩)
            (fun _ hl2 _ => noGlobalAt_of_sepList hl2
              (show AllNonGlobal _ from ⟨ownedEntryAny_nonGlobal, slot_nonGlobal (by decide),
                slot_nonGlobal (by decide), slot_nonGlobal (by decide),
                sobj_nonGlobal (by decide), trivial⟩) hNoGlob)
          obtain ⟨wReal, hreal, hre⟩ := hS.head_elim
          rcases hreal with ⟨hn0, _, _⟩ | ⟨_, rfl, hl⟩ | ⟨_, ab', ablk', rfl, hsz', hba', hcopy, hl⟩
          · -- `n == 0`: impossible since `cap > 0`
            dsimp at hn0; rw [hreqToNat] at hn0; omega
          · -- `realloc` failed (`m == NULL`): `free(elemp); return -1;`
            have hArrBack : EntryPtrArr ab cap entries wReal := by
              have hraw' : rawBlk .heap ab ablk wReal := by simpa [sepList, sep_emp_right] using hl
              exact ⟨ablk, hraw'.1, hraw'.2.1, hraw'.2.2, hablk⟩
            replace hS := St.flat_head (hre _ (show sepList [EntryPtrArr ab cap entries] wReal by
              simpa [sepList, sep_emp_right] using hArrBack))
            clear hre hl; simp only [List.cons_append, List.nil_append] at hS
            c_steps
            c_fn_name [0, 1, 2, 3, 4, 5, 6]
            c_steps
            c_call [2] () (fun h' hl => by
              have ho : OwnedEntryAny prog.tags bNew h' := by simpa [sepList, sep_emp_right] using hl
              exact .inr ⟨bNew, 144, rfl, ho.toHeapBlock⟩)
            replace hS := hS.drop_emp (fun _ hh => hh)
            c_steps
            c_exit (fun _ hl => .inl ⟨rfl, by
              simp only [sepList, sep_emp_right]
              obtain ⟨hA, hV, hd, rfl, ha1, hv1⟩ := hl
              have hv1' : sobj prog.tags .heap vb vecL (vecRec ab cap entries.length) hV := by
                simpa [sepList, sep_emp_right] using hv1
              exact ⟨ab, cap, hcap, hle, ⟨hV, hA, hd.symm, PMem.union_comm hd, hv1',
                by simpa [sepList, sep_emp_right] using ha1⟩⟩⟩)
          · -- `realloc` succeeded (`m = .ptr ab' 0`): `v->entry = m; v->max *= 2;`
            have hArrNew : EntryPtrArr ab' (cap * 2) entries wReal := by
              have hraw' : rawBlk .heap ab' ablk' wReal := by simpa [sepList, sep_emp_right] using hl
              dsimp only at hsz' hcopy
              exact ⟨ablk', hraw'.1, hraw'.2.1, hraw'.2.2,
                hablk.of_realloc (by omega) (by rw [hsz', hreqToNat]) hba'
                  (fun i hi => hcopy i (by rw [← hsz']; exact hi))⟩
            replace hS := St.flat_head (hre _ (show sepList [EntryPtrArr ab' (cap * 2) entries] wReal by
              simpa [sepList, sep_emp_right] using hArrNew))
            clear hre hl; simp only [List.cons_append, List.nil_append] at hS
            -- Allocate `m = .ptr ab' 0`, check `if (m)`, run `v->entry = m; v->max *= 2;`
            c_steps
            -- Step `v->max *= 2` via `SafeN.cell_assign_op`
            refine SafeN.cell_assign_op (o := 16)
              (cv := .int .i32 (BitVec.ofInt 32 ((BitVec.ofInt 32 (cap : Int)).toInt * 2)))
              rfl rfl hS (by c_nth) rfl rfl rfl rfl rfl
              (applyBinary_i32_mul_2 prog.tags _ (BitVec.ofInt 32 (cap : Int)) (by omega) (by omega))
              (by simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
                IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast, BitVec.ofInt_toInt]) ?_
            intro mMul hS
            dsimp only [replaceAt] at hS
            c_steps
            -- Normalize `sobj` record to `vecRec ab' (cap * 2) entries.length` and reorder atoms to match join!
            refine hjoin ⟨ab', cap * 2, hcap2, by omega⟩ _ _ ?_
            obtain ⟨hAll, hlAll, hHAll⟩ := hS
            refine ⟨hAll, ?_, hHAll⟩
            obtain ⟨ha, hr1, hd1, heq1, hArr0,
              ⟨ho, hr2, hd2, heq2, hOwn0,
              ⟨he, hr3, hd3, heq3, hEl0,
              ⟨hem, hr4, hd4, heq4, hEm0,
              ⟨hv, hr5, hd5, heq5, hV0, hSobj0⟩⟩⟩⟩⟩ := hlAll
            have hSobj0' : sobj prog.tags .heap vb vecL (vecRec ab' (cap * 2) entries.length) hr5 := by
              refine sobj_of_rec (by simpa [sepList, sep_emp_right] using hSobj0) ?_
              simp [AllSet, setFld, vecRec, recOf, List.lookup, hcapNat]
            have hl5 : sepList [OwnedEntryAny prog.tags bNew,
                slot prog.tags .stack bElemp (.ptr .void) (some (.ptr bNew 0)),
                slot prog.tags .stack bElem (.ptr (.const_ entryT)) (some (.ptr eb 0)),
                slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
                sobj prog.tags .heap vb vecL (vecRec ab' (cap * 2) entries.length)] hr1 :=
              ⟨ho, hr2, hd2, heq2, hOwn0,
                ⟨he, hr3, hd3, heq3, hEl0,
                  ⟨hem, hr4, hd4, heq4, hEm0,
                    ⟨hv, hr5, hd5, heq5, hV0, by simpa [sepList, sep_emp_right] using hSobj0'⟩⟩⟩⟩
            have hArr0' : sepList [EntryPtrArr ab' (cap * 2) entries] ha := by
              simpa [sepList, sep_emp_right] using hArr0
            have hres := sepList_append_iff.mpr ⟨hr1, ha, hd1.symm, heq1.trans (PMem.union_comm hd1), hl5, hArr0'⟩
            simpa [List.cons_append, List.nil_append] using hres
        · -- `v->max != v->cur`: `entries.length < cap`, jump straight to join
          exact hjoin ⟨ab, cap, hcap, by omega⟩ _ _ hS
  · -- Statement 1: evaluate `if (v->cur == v->max && v->max > 2147483647 / 2) return -1;`
    c_steps
    · -- `v->cur == v->max` and `v->max > 1073741823`: `return -1;`
      c_exit (fun _ hl => .inl ⟨rfl, by
        simp only [sepList, sep_emp_right]
        exact ⟨ab, cap, hcap, hle, hl⟩⟩)
    · -- `v->cur == v->max` and `v->max ≤ 1073741823`: continue to join
      exact hjoin ⟨.inr ⟨by omega, by omega⟩⟩ _ _ hS
    · -- `v->cur != v->max`: `entries.length < cap`, continue to join
      c_exec_step
      exact hjoin ⟨.inl (by omega)⟩ _ _ hS

/-! ## 11. `suffix_merge_duplicates` Body Proof -/

private structure SmdLoop (origCur cap : Nat) where
  keptPrefix : List BlockId
  curB : BlockId
  it : Nat
  rem : List BlockId
  hbound : keptPrefix.length + 1 ≤ it
  hsum : it + rem.length = origCur

set_option maxHeartbeats 1500000 in
theorem suffix_merge_duplicates_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} (hL : VecLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (vecΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "suffix_merge_duplicates" pslTU_fn_suffix_merge_duplicates
      (suffixMergeDuplicatesSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  have hflE := hasLayout_entryL prog.tags
  have hp_cmp := hL.proto_suffix_compare
  have hp_free := hL.proto_free
  have he_cmp := hL.no_enum "suffix_compare" (by simp [vecCallees])
  have he_free := hL.no_enum "free" (by simp [vecCallees])
  have hu_cmp := hL.unbound "suffix_merge_duplicates" "suffix_compare"
    (by simp [vecCallers]) (by simp [vecCallees])
  have hu_free := hL.unbound "suffix_merge_duplicates" "free"
    (by simp [vecCallers]) (by simp [vecCallees])
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => hl)
  | some vb_ent =>
    obtain ⟨vb, entries⟩ := vb_ent
    obtain ⟨rfl, hl⟩ := hpre
    -- Unpack `OwnedVec` into `[sobj vb, EntryPtrArr ab cap entries, sepList (entries.map OwnedEntry)]`
    obtain ⟨h0, h0e, _, heq0, hOv, h0emp⟩ := hl
    have h0eq : h0e = PMem.empty := h0emp
    rw [h0eq, PMem.union_empty_right] at heq0
    obtain ⟨hsh, hent, hd1, heq1, hsh', hent'⟩ := sepList_append_iff.mp hOv
    have hsh'' : VecShell prog.tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
    obtain ⟨ab, cap, hcap, hlenCap, hshList⟩ := hsh''
    have hcapMax := hcap.le_max
    have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
      ofInt32_toInt_of_range (by omega)
    have hcurNat : (BitVec.ofNat 32 entries.length).toInt = (entries.length : Int) := by
      simpa [BitVec.ofInt_natCast] using hcurToInt
    have hlUnpack : sepList [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
        EntryPtrArr ab cap entries, sepList (entries.map (OwnedEntry prog.tags))] h := by
      rw [heq0, heq1]
      have := sepList_append_iff.mpr ⟨hsh, hent, hd1, rfl, hshList,
        show sepList [sepList (entries.map (OwnedEntry prog.tags))] hent by
          simpa [sepList, sep_emp_right] using hent'⟩
      simpa [List.cons_append, List.nil_append] using this
    refine body_enter (atoms0 := [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
        EntryPtrArr ab cap entries, sepList (entries.map (OwnedEntry prog.tags))])
      rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hlUnpack ?_
    intro m1 hS
    let bV : BlockId := m.nextBlock
    -- Allocate `it`, `n` and stop at `if (!v || v->cur < 2) return;`
    c_to_if
    rename_i mItA mNA
    let bIt : BlockId := m1.nextBlock
    let bN : BlockId := mItA.nextBlock
    c_steps
    · -- `v->cur < 2`: return unchanged `OwnedVec`
      c_exit (fun _ hl => ⟨entries, by
        obtain ⟨hv, hr1, hdV, rfl, hSobj, ⟨ha, he, hdA, rfl, hArr, hEnt⟩⟩ := hl
        have hEnt' : sepList (entries.map (OwnedEntry prog.tags)) he := by
          simpa [sepList, sep_emp_right] using hEnt
        have hdVA : PMem.Disj hv ha := fun x => by
          rcases hdV x with h' | h'
          · exact .inl h'
          · rw [PMem.union_none] at h'; exact .inr h'.1
        have hShell : VecShell prog.tags vb entries (PMem.union hv ha) :=
          ⟨ab, cap, hcap, hlenCap,
            ⟨hv, ha, hdVA, rfl, hSobj, by simpa [sepList, sep_emp_right] using hArr⟩⟩
        have hdShellEnt : PMem.Disj (PMem.union hv ha) he := fun x => by
          rcases hdA x with h' | h'
          · rcases hdV x with hVn | h1n
            · rw [PMem.union_none]; exact .inl ⟨hVn, h'⟩
            · rw [PMem.union_none] at h1n; exact .inr h1n.2
          · exact .inr h'
        simp only [sepList, sep_emp_right, OwnedVec]
        rw [sepList_append_iff]
        exact ⟨PMem.union hv ha, he, hdShellEnt, (PMem.union_assoc hv ha he).symm,
          by simpa [sepList, sep_emp_right] using hShell, hEnt'⟩⟩)
    · -- `v->cur ≥ 2`: `entries = b0 :: rem0`
      have hge2 : 2 ≤ entries.length := by omega
      cases hEnts : entries with
      | nil => rw [hEnts] at hge2; simp at hge2
      | cons b0 rem0 =>
        rw [hEnts] at hS hlenCap hcurToInt hcurNat hge2
        have hcurBmod : ((rem0.length : Int) + 1).bmod 4294967296 = (rem0.length : Int) + 1 := by
          have := hcurToInt
          simp only [List.length_cons, BitVec.toInt_ofInt, Nat.reducePow] at this
          exact this
        -- Convert `EntryPtrArr ab cap (b0 :: rem0)` (index 4) to `MergePtrArr ab cap [b0] 1 rem0`
        -- and unpack `sepList ((b0 :: rem0).map OwnedEntry)` (index 5) into `[OwnedEntry b0, sepList (rem0.map OwnedEntry)]`
        obtain ⟨hA, hR, hArr, hRest, hdA, hHA⟩ := hS.focus (i := 4) rfl
        replace hS := St.of_replace (i := 4) rfl hArr.toMergePtrArr hRest hdA hHA
        dsimp only [replaceAt] at hS
        rw [List.map_cons] at hS
        replace hS := St.flat_tail_cons (i := 5) rfl hS
        dsimp only [removeAt, List.append_cons, List.cons_append, List.nil_append] at hS
        -- Step `for (n = 0, it = 1; ...)`
        c_to_loop
        c_steps
        rename_i _ mLoop0
        -- Add empty `sepList ([].map OwnedEntry)` to match loop invariant
        have hS0 : St mLoop0
            [slot prog.tags .stack bN (.int .i32) (some (.int .i32 (BitVec.ofInt 32 0))),
             slot prog.tags .stack bIt (.int .i32) (some (.int .i32 (BitVec.ofInt 32 1))),
             slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
             sobj prog.tags .heap vb vecL (vecRec ab cap (b0 :: rem0).length),
             MergePtrArr ab cap ([] ++ [b0]) 1 rem0,
             sepList (([] : List BlockId).map (OwnedEntry prog.tags)),
             OwnedEntry prog.tags b0,
             sepList (rem0.map (OwnedEntry prog.tags))] F := by
          obtain ⟨hAll, hlAll, hHAll⟩ := hS
          refine ⟨hAll, ?_, hHAll⟩
          obtain ⟨h1, hr1, hd1, heq1, a1, ⟨h2, hr2, hd2, heq2, a2, ⟨h3, hr3, hd3, heq3, a3,
            ⟨h4, hr4, hd4, heq4, a4, ⟨h5, hr5, hd5, heq5, a5, h6⟩⟩⟩⟩⟩ := hlAll
          exact ⟨h1, hr1, hd1, heq1, a1, ⟨h2, hr2, hd2, heq2, a2, ⟨h3, hr3, hd3, heq3, a3,
            ⟨h4, hr4, hd4, heq4, a4, ⟨h5, hr5, hd5, heq5, a5,
              ⟨PMem.empty, hr5, PMem.disj_empty_left _, (PMem.union_empty_left _).symm, rfl, h6⟩⟩⟩⟩⟩⟩
        replace hS := hS0; clear hS0
        c_loop (fun (a : SmdLoop (b0 :: rem0).length cap) =>
          [slot prog.tags .stack bN (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (a.keptPrefix.length : Int)))),
           slot prog.tags .stack bIt (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (a.it : Int)))),
           slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
           sobj prog.tags .heap vb vecL (vecRec ab cap (b0 :: rem0).length),
           MergePtrArr ab cap (a.keptPrefix ++ [a.curB]) a.it a.rem,
           sepList (a.keptPrefix.map (OwnedEntry prog.tags)),
           OwnedEntry prog.tags a.curB,
           sepList (a.rem.map (OwnedEntry prog.tags))])
          ⟨[], b0, 1, rem0, Nat.le_refl 1, by simp; omega⟩
        obtain ⟨keptPrefix, curB, it, rem, hbound, hsum⟩ := a
        dsimp only at hS
        have hitLe : it ≤ (b0 :: rem0).length := by omega
        have hnToInt : (BitVec.ofInt 32 (keptPrefix.length : Int)).toInt = (keptPrefix.length : Int) :=
          ofInt32_toInt_of_range (by omega)
        have hitToInt : (BitVec.ofInt 32 (it : Int)).toInt = (it : Int) :=
          ofInt32_toInt_of_range (by omega)
        have hitNat : (BitVec.ofNat 32 it).toInt = (it : Int) := by
          simpa [BitVec.ofInt_natCast] using hitToInt
        -- Loop condition: `it < v->cur`
        c_step_core
        c_exec_step -- 1: read_var it
        c_exec_step -- 2: bin_lhs
        c_exec_step -- 3: arrow
        c_exec_step -- 4: read_var v
        c_exec_step -- 5: arrow_read v->cur
        c_exec_step -- 6: binop <
        c_exec_step -- 7: loop_cond_int
        · -- Body: `it < (b0 :: rem0).length`, so `rem = nextB :: remTail`
          have hremPos : 0 < rem.length := by
            simp only [List.length_cons] at hsum; rw [hcurBmod, hitNat] at hc; omega
          cases hRem : rem with
          | nil => rw [hRem] at hremPos; simp at hremPos
          | cons nextB remTail =>
            rw [hRem] at hS hsum
            rw [List.map_cons] at hS
            replace hS := St.flat_tail_cons (i := 7) rfl hS
            dsimp only [removeAt, List.append_cons, List.cons_append, List.nil_append] at hS
            -- Atoms: 0:bN, 1:bIt, 2:bV, 3:sobj vb, 4:MergePtrArr, 5:keptPrefix, 6:curB, 7:nextB, 8:remTail
            have hkeptIdx : keptPrefix.length < (keptPrefix ++ [curB]).length := by simp
            have hkeptGet : (keptPrefix ++ [curB])[keptPrefix.length]'hkeptIdx = curB := by
              simp
            -- `if (suffix_compare(v->entry[n], v->entry[it]) == 0)`
            refine SafeN.of_det rfl ?_
            refine SafeN.of_det rfl ?_
            refine SafeN.of_det rfl ?_
            refine SafeN.fn_name (lookup_cons_eq rfl (lookup_cons_eq rfl (lookup_paramEnv_eq rfl hu_cmp))) he_cmp hp_cmp ?_
            c_exec_step -- 1: callFnF
            c_exec_step -- 2: index
            c_exec_step -- 3: arrow
            c_exec_step -- 4: read_var v
            c_exec_step -- 5: arrow_read v->entry
            c_exec_step -- 6: indexBaseF
            c_exec_step -- 7: read_var n
            refine SafeN.mergePtrArr_read_kept hS (by c_nth) rfl hnToInt (by omega)
              (by simp) rfl ?_
            simp only [Int.toNat_natCast, hkeptGet]
            c_exec_step -- 1: call_arg_next
            c_exec_step -- 2: index
            c_exec_step -- 3: arrow
            c_exec_step -- 4: read_var v
            c_exec_step -- 5: arrow_read v->entry
            c_exec_step -- 6: indexBaseF
            c_exec_step -- 7: read_var it
            refine SafeN.mergePtrArr_read_rem0 hS (by c_nth) rfl hitToInt rfl ?_
            -- Call `suffix_compare(curB, nextB)` lending `OwnedEntry curB` (idx 6) and `OwnedEntry nextB` (idx 7)
            c_call_lend [] (curB, nextB) (fun _ hl => ⟨rfl, hl⟩)
              (fun hLent hl2 _ => by
                have hcur : EntryRO prog.tags (hLent.union F) curB := by
                  obtain ⟨h1, h2, _, heq, ⟨fl1, blk1, rfl, _, _, ⟨hob1⟩⟩, _⟩ :=
                    (sepList_nth (i := 6) rfl).mp hl2
                  exact hob1.toEntryRO (PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
                have hnxt : EntryRO prog.tags (hLent.union F) nextB := by
                  obtain ⟨h1, h2, _, heq, ⟨fl2, blk2, rfl, _, _, ⟨hob2⟩⟩, _⟩ :=
                    (sepList_nth (i := 7) rfl).mp hl2
                  exact hob2.toEntryRO (PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))))
                exact ⟨hcur.toKey, hnxt.toKey⟩)
            c_open ⟨⟨cmpRes, rfl⟩, hl⟩
            c_exec_step -- 1: bin_lhs
            c_exec_step -- 2: lit 0
            c_exec_step -- 3: binop ==
            c_exec_step -- 4: branch_int
            · -- `cmpRes == 0`: `v->entry[n]->flags |= v->entry[it]->flags; free(v->entry[it]);`
              c_exec_step -- 1: block
              c_exec_step -- 2: exprStmt
              c_exec_step -- 3: assign
              c_exec_step -- 4: arrow .lval
              c_exec_step -- 5: index
              c_exec_step -- 6: arrow .rval
              c_exec_step -- 7: read_var v
              c_exec_step -- 8: arrow_read v->entry
              c_exec_step -- 9: indexBaseF
              c_exec_step -- 10: read_var n
              refine SafeN.mergePtrArr_read_kept hS (by c_nth) rfl hnToInt (by omega)
                (by simp) rfl ?_
              simp only [Int.toNat_natCast, hkeptGet]
              c_exec_step -- 1: arrow_lval flags
              c_exec_step -- 2: assignLhsF
              c_exec_step -- 3: arrow .rval
              c_exec_step -- 4: index
              c_exec_step -- 5: arrow .rval
              c_exec_step -- 6: read_var v
              c_exec_step -- 7: arrow_read v->entry
              c_exec_step -- 8: indexBaseF
              c_exec_step -- 9: read_var it
              -- Evaluate RHS `v->entry[it]->flags`
              refine SafeN.mergePtrArr_read_rem0 hS (by c_nth) rfl hitToInt rfl ?_
              refine SafeN.ownedEntry_arrow_flags hS (by c_nth) rfl rfl ?_
              intro flIt
              -- Perform compound assignment `|=` on `OwnedEntry curB`
              refine SafeN.ownedEntry_bitor_flags hS (by c_nth) rfl ?_
              intro _ mOr hS
              -- `free(v->entry[it]);`
              c_exec_step -- 1: discard
              c_exec_step -- 2: stmts
              c_exec_step -- 3: exprStmt
              c_exec_step -- 4: call
              refine SafeN.fn_name (lookup_cons_eq rfl (lookup_cons_eq rfl (lookup_paramEnv_eq rfl hu_free))) he_free hp_free ?_
              c_exec_step -- 1: callFnF
              c_exec_step -- 2: index
              c_exec_step -- 3: arrow
              c_exec_step -- 4: read_var v
              c_exec_step -- 5: arrow_read v->entry
              c_exec_step -- 6: indexBaseF
              c_exec_step -- 7: read_var it
              refine SafeN.mergePtrArr_read_rem0 hS (by c_nth) rfl hitToInt rfl ?_
              c_call [7] () (fun h' hl => by
                have ho : OwnedEntry prog.tags nextB h' := by simpa [sepList, sep_emp_right] using hl
                exact .inr ⟨nextB, 144, rfl, ho.toHeapBlock⟩)
              replace hS := hS.drop_emp (fun _ hh => hh)
              dsimp only [removeAt] at hS
              -- Weaken `MergePtrArr` from `(it, nextB :: remTail)` to `(it + 1, remTail)`
              obtain ⟨hM, hR, hMArr, hRest, hdM, hHM⟩ := hS.focus (i := 4) rfl
              replace hS := St.of_replace (i := 4) rfl hMArr.drop_rem hRest hdM hHM
              dsimp only [replaceAt] at hS
              -- Loop increment `it++`
              c_exec_step -- 1: discard free(...)
              c_exec_step -- 2: stmts []
              c_exec_step -- 3: block_end (if body)
              c_exec_step -- 4: block_end (for body)
              c_exec_step -- 5: loop_step
              c_exec_step -- 6: incDec
              c_exec_step -- 7: var .lval it
              refine SafeN.i32_inc_dec (d := 1) hS (i := 1) rfl rfl rfl rfl rfl rfl rfl
                (by omega) (.inr ⟨rfl, rfl⟩) ?_
              intro _ hS
              dsimp only [replaceAt] at hS
              c_steps
              have hit1 : (BitVec.ofInt 32 (it : Int)).toInt + 1 = ((it + 1 : Nat) : Int) := by omega
              simp only [hit1] at hS
              exact ih ⟨keptPrefix, curB, it + 1, remTail, by omega,
                by simp only [List.length_cons] at hsum ⊢; omega⟩ _ _ hS
            · -- `cmpRes != 0`: `v->entry[++n] = v->entry[it];`
              -- Step `++n` on `bN` (index 0)
              c_exec_step -- 1: exprStmt
              c_exec_step -- 2: assign
              c_exec_step -- 3: index .lval
              c_exec_step -- 4: arrow .rval
              c_exec_step -- 5: read_var v
              c_exec_step -- 6: arrow_read v->entry
              c_exec_step -- 7: indexBaseF
              c_exec_step -- 8: incDec
              c_exec_step -- 9: var .lval
              refine SafeN.i32_inc_dec hS (i := 0) rfl rfl rfl rfl rfl (rfl : (1 : Int) = _) rfl
                (by omega) (.inl ⟨rfl, rfl⟩) ?_
              intro _ hS
              dsimp only [replaceAt] at hS
              -- `v->entry[++n]` lvalue with `mods = [⟨bN, 0, 4⟩]`
              have hn1 : (BitVec.ofInt 32 (keptPrefix.length : Int)).toInt + 1 =
                  ((keptPrefix.length + 1 : Nat) : Int) := by omega
              simp only [hn1] at hS ⊢
              have hn1ToInt : (BitVec.ofInt 32 ((keptPrefix.length + 1 : Nat) : Int)).toInt =
                  ((keptPrefix.length + 1 : Nat) : Int) :=
                ofInt32_toInt_of_range (by omega)
              refine SafeN.mergePtrArr_index_lval hS (by c_nth) rfl hn1ToInt (by omega)
                (by
                  have h1 : it + (remTail.length + 1) = rem0.length + 1 := by
                    simpa only [List.length_cons] using hsum
                  have h2 : rem0.length + 1 ≤ cap := by
                    simpa only [List.length_cons] using hlenCap
                  omega) ?_
              -- Now evaluate RHS `v->entry[it]` with `mods = [⟨bN, 0, 4⟩]`
              have hneV : bN ≠ bV := st_block_ne hS (i := 0) (j := 2) rfl rfl isBlock_slot isBlock_slot (by decide)
              have hneIt : bN ≠ bIt := st_block_ne hS (i := 0) (j := 1) rfl rfl isBlock_slot isBlock_slot (by decide)
              have hneVb : bN ≠ vb := st_block_ne hS (i := 0) (j := 3) rfl rfl isBlock_slot isBlock_sobj (by decide)
              have hneAb : bN ≠ ab := st_block_ne hS (i := 0) (j := 4) rfl rfl isBlock_slot isBlock_mergePtrArr (by decide)
              have hmodsAb_it : ModSet.conflicts [⟨bN, 0, sizeofTy prog.tags (.int .i32)⟩]
                  ab (Int64.ofInt ((it : Int) * 8)) 8 = false := by
                simp [ModSet.conflicts, beq_false_of_ne hneAb]
              have hmodsAb_n1 : ModSet.conflicts [⟨bN, 0, sizeofTy prog.tags (.int .i32)⟩]
                  ab (Int64.ofInt (((keptPrefix ++ [curB]).length : Int) * 8)) 8 = false := by
                simp [ModSet.conflicts, beq_false_of_ne hneAb]
              c_exec_step -- 1: assignLhsF
              c_exec_step -- 2: index
              c_exec_step -- 3: arrow
              c_exec_step -- 4: read_var v
              c_exec_step -- 5: arrow_read v->entry
              c_exec_step -- 6: indexBaseF
              c_exec_step -- 7: read_var it
              refine SafeN.mergePtrArr_read_rem0 hS (by c_nth) rfl hitToInt hmodsAb_it ?_
              -- Assign `v->entry[n + 1] = .ptr nextB 0`
              have hlenKept : ((keptPrefix.length + 1 : Nat) : Int) = ((keptPrefix ++ [curB]).length : Int) := by simp
              rw [hlenKept]
              refine SafeN.mergePtrArr_assign_next hS (by c_nth) hmodsAb_n1 ?_
              intro mWr hS
              dsimp only [replaceAt] at hS
              -- Pack `[keptPrefix, curB]` into `(keptPrefix ++ [curB]).map OwnedEntry`!
              have hS' : St mWr
                  [slot prog.tags .stack bN (.int .i32) (some (.int .i32 (BitVec.ofInt 32 ((keptPrefix ++ [curB]).length : Int)))),
                   slot prog.tags .stack bIt (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (it : Int)))),
                   slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
                   sobj prog.tags .heap vb vecL (vecRec ab cap (b0 :: rem0).length),
                   MergePtrArr ab cap ((keptPrefix ++ [curB]) ++ [nextB]) (it + 1) remTail,
                   sepList ((keptPrefix ++ [curB]).map (OwnedEntry prog.tags)),
                   OwnedEntry prog.tags nextB,
                   sepList (remTail.map (OwnedEntry prog.tags))] F := by
                obtain ⟨hAll, hlAll, hHAll⟩ := hS
                refine ⟨hAll, ?_, hHAll⟩
                obtain ⟨h0, hr0, hd0, heq0, a0, ⟨h1, hr1, hd1, heq1, a1, ⟨h2, hr2, hd2, heq2, a2,
                  ⟨h3, hr3, hd3, heq3, a3, ⟨h4, hr4, hd4, heq4, a4,
                  ⟨h5, hr5, hd5, heq5, a5, ⟨h6, hr6, hd6, heq6, a6, h7⟩⟩⟩⟩⟩⟩⟩ := hlAll
                have hd56 : PMem.Disj h5 h6 := fun x => by
                  rcases hd5 x with h' | h'
                  · exact .inl h'
                  · rw [heq6, PMem.union_none] at h'; exact .inr h'.1
                have hd56_6 : PMem.Disj (PMem.union h5 h6) hr6 := fun x => by
                  rcases hd6 x with h' | h'
                  · rcases hd5 x with h5n | h56n
                    · rw [PMem.union_none]; exact .inl ⟨h5n, h'⟩
                    · rw [heq6, PMem.union_none] at h56n; exact .inr h56n.2
                  · exact .inr h'
                have hPack : sepList ((keptPrefix ++ [curB]).map (OwnedEntry prog.tags)) (PMem.union h5 h6) := by
                  rw [List.map_append, sepList_append_iff]
                  exact ⟨h5, h6, hd56, rfl, a5, by simpa [sepList, sep_emp_right] using a6⟩
                have hN_eq : BitVec.ofInt 32 ((keptPrefix.length + 1 : Nat) : Int) =
                    BitVec.ofInt 32 ((keptPrefix ++ [curB]).length : Int) := by simp
                rw [hN_eq] at a0
                exact ⟨h0, hr0, hd0, heq0, a0, ⟨h1, hr1, hd1, heq1, a1, ⟨h2, hr2, hd2, heq2, a2,
                  ⟨h3, hr3, hd3, heq3, a3, ⟨h4, hr4, hd4, heq4, a4,
                    ⟨PMem.union h5 h6, hr6, hd56_6, by rw [heq5, heq6, PMem.union_assoc], hPack, h7⟩⟩⟩⟩⟩⟩
              replace hS := hS'; clear hS'
              -- Loop increment `it++`
              c_exec_step -- 1: discard assign
              c_exec_step -- 2: block_end (for body)
              c_exec_step -- 3: loop_step
              c_exec_step -- 4: incDec
              c_exec_step -- 5: var .lval it
              refine SafeN.i32_inc_dec (d := 1) hS (i := 1) rfl rfl rfl rfl rfl rfl rfl
                (by omega) (.inr ⟨rfl, rfl⟩) ?_
              intro _ hS
              dsimp only [replaceAt] at hS
              c_steps
              have hit1 : (BitVec.ofInt 32 (it : Int)).toInt + 1 = ((it + 1 : Nat) : Int) := by omega
              simp only [hit1] at hS
              exact ih ⟨keptPrefix ++ [curB], nextB, it + 1, remTail,
                by simp; omega, by simp only [List.length_cons] at hsum ⊢; omega⟩ _ _ hS
        · -- Exit loop: `it == (b0 :: rem0).length`, so `rem = []`!
          have hremNil : rem = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hsum; rw [hcurBmod, hitNat] at hc; omega)
          subst hremNil
          have hnNat : (BitVec.ofNat 32 keptPrefix.length).toInt = (keptPrefix.length : Int) := by
            simpa [BitVec.ofInt_natCast] using hnToInt
          -- `v->cur = n + 1;`
          c_steps
          · -- Pop `n`, `it`, `v` and reassemble `OwnedVec prog.tags vb (keptPrefix ++ [curB])`!
            c_exit (fun _ hl => ⟨keptPrefix ++ [curB], by
              obtain ⟨hV, hr1, hd1, rfl, hSobj,
                ⟨hA, hr2, hd2, rfl, hMArr,
                ⟨hKP, hr3, hd3, rfl, hKept,
                ⟨hC, hEmp, hd4, rfl, hCur, hRem⟩⟩⟩⟩ := hl
              have hRemEq : hEmp = PMem.empty := by simpa [sepList, sep_emp_right, emp] using hRem
              rw [hRemEq, PMem.union_empty_right] at hd1 hd2 hd3 ⊢
              have hSobj' : sobj prog.tags .heap vb vecL
                  (vecRec ab cap (keptPrefix ++ [curB]).length) hV := by
                refine sobj_of_rec hSobj ?_
                have hcurNew : BitVec.ofInt 32 (BitVec.ofInt 32 ((BitVec.ofNat 32 keptPrefix.length).toInt + 1)).toInt =
                    BitVec.ofInt 32 ((keptPrefix ++ [curB]).length : Int) := by
                  rw [hnNat, show ((keptPrefix.length : Int) + 1) = ((keptPrefix ++ [curB]).length : Int) by simp]
                  rw [ofInt32_toInt_of_range (by simp; omega)]
                simp only [AllSet, setFld, vecRec, recOf, List.lookup, hcurNew]
                exact ⟨rfl, rfl, rfl, rfl, trivial⟩
              have hArr' : EntryPtrArr ab cap (keptPrefix ++ [curB]) hA := hMArr.toEntryPtrArr
              have hdVA : PMem.Disj hV hA := fun x => by
                rcases hd1 x with h' | h'
                · exact .inl h'
                · rw [PMem.union_none] at h'; exact .inr h'.1
              have hShell : VecShell prog.tags vb (keptPrefix ++ [curB]) (PMem.union hV hA) :=
                ⟨ab, cap, hcap, by simp; omega,
                  ⟨hV, hA, hdVA, rfl, hSobj', by simpa [sepList, sep_emp_right] using hArr'⟩⟩
              have hEnts' : sepList ((keptPrefix ++ [curB]).map (OwnedEntry prog.tags))
                  (PMem.union hKP hC) := by
                rw [List.map_append, sepList_append_iff]
                exact ⟨hKP, hC, hd3, rfl, hKept, by simpa [sepList, sep_emp_right] using hCur⟩
              have hdShellEnt : PMem.Disj (PMem.union hV hA) (PMem.union hKP hC) := fun x => by
                rcases hd2 x with h' | h'
                · rcases hd1 x with hVn | h1n
                  · rw [PMem.union_none]; exact .inl ⟨hVn, h'⟩
                  · rw [PMem.union_none] at h1n; exact .inr h1n.2
                · exact .inr h'
              simp only [sepList, sep_emp_right, OwnedVec]
              rw [sepList_append_iff]
              exact ⟨PMem.union hV hA, PMem.union hKP hC, hdShellEnt,
                (PMem.union_assoc hV hA (PMem.union hKP hC)).symm,
                by simpa [sepList, sep_emp_right] using hShell, hEnts'⟩⟩)
          · have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
            omega

end Libpsl.PslSafety
