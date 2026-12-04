import SepLogic.PCM.Wand
import SepLogic.Scalar

/-!
# Orthogonal Spatial Atoms, Typed Views, Unions & Borrows (`SepLogic.PCM.Atoms`)

Four orthogonal, composable atomic assertions over the byte-granular fractional PCM
(`SepLogic.PCM.Core` + `SepLogic.PCM.Wand`), matching VST / RefinedC / CN:

1. **`Dealloc b sz kd`**: exclusive deallocation authority for `free` / `freeStack`.
2. **`BlockInfo b bm`**: duplicable (`Duplicable`) allocation metadata.
3. **`PointsToRaw b o q bs`** and **`Uninit b o n`**: exact byte-slice ownership
   supporting lossless slice splitting/merging and fractional permission splitting/merging.
4. **Typed Views & Composite Objects**:
   - `PointsTo tags b o q ty v`: typed scalar points-to (`data_at` / `field_at`) with
     bidirectional byte↔typed reinterpretation, `4 × u8 ↔ u32` word-braiding,
     `u16 ↔ i16` and `2 × u16 ↔ u32` union switches, and `memset(0)` zero-initialization.
   - `ArrayAt tags b o q el vs`: contiguous typed array at arbitrary offset `o` with
     slice split/merge, fractional split/merge, and element magic-wand borrow (`-∗`).
   - `FieldAt` / `StructFields`: recursive composite struct/union layout supporting
     scalars, embedded arrays, nested structs, raw slices, and uninit padding with
     field-level and nested magic-wand borrows (`-∗`).
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

/-! ## 1. Exclusive Deallocation Token (`Dealloc`) & Duplicable Metadata (`BlockInfo`) -/

/-- Exclusive deallocation authority for block `b` of size `sz` and allocation kind `kd`. -/
def Dealloc (b : BlockId) (sz : Nat) (kd : AllocKind) : PProp :=
  fun h => h = Heaplet.deallocOnly b sz kd

/-- Persistent (duplicable) block metadata assertion for block `b`. -/
def BlockInfo (b : BlockId) (bm : BlockMeta) : PProp :=
  fun h => h = Heaplet.metaOnly b bm

theorem Dealloc_excl (b : BlockId) (sz1 sz2 : Nat) (kd1 kd2 : AllocKind) :
    Dealloc b sz1 kd1 ∗ Dealloc b sz2 kd2 ⊢ ⌜False⌝ := by
  rintro _ ⟨h1, h2, hc, rfl, rfl, rfl⟩
  exfalso
  rcases hc.2.2 b with h1b | h2b
  · simp [Heaplet.deallocOnly] at h1b
  · simp [Heaplet.deallocOnly] at h2b

instance (b : BlockId) (bm : BlockMeta) : Duplicable (BlockInfo b bm) where
  dup := by
    rintro h rfl
    exact ⟨Heaplet.metaOnly b bm, Heaplet.metaOnly b bm,
      Heaplet.compat_metaOnly_self b bm, (Heaplet.op_metaOnly_self b bm).symm, rfl, rfl⟩

theorem BlockInfo_dup_equiv (b : BlockId) (bm : BlockMeta) :
    BlockInfo b bm ∗ BlockInfo b bm ⊣⊢ BlockInfo b bm := by
  apply Equiv.of_entails
  · rintro _ ⟨h1, h2, _, rfl, rfl, rfl⟩
    exact Heaplet.op_metaOnly_self b bm
  · exact duplicable_dup (BlockInfo b bm)

theorem BlockInfo_agree (b : BlockId) (bm1 bm2 : BlockMeta) :
    BlockInfo b bm1 ∗ BlockInfo b bm2 ⊢ ⌜bm1 = bm2⌝ ∗ BlockInfo b bm1 := by
  rintro _ ⟨h1, h2, hc, rfl, rfl, rfl⟩
  have heq : bm1 = bm2 := hc.2.1 b bm1 bm2 (by simp [Heaplet.metaOnly]) (by simp [Heaplet.metaOnly])
  subst heq
  refine ⟨Heaplet.empty, Heaplet.metaOnly b bm1, Heaplet.compat_empty_left _, ?_, ⟨rfl, rfl⟩, rfl⟩
  rw [Heaplet.op_empty_left, Heaplet.op_metaOnly_self]

/-! ## 2. Raw Byte-Slice Ownership (`PointsToRaw`) -/

/-- Exact byte-slice ownership of `[o, o + bs.length)` in block `b` with fraction `q`. -/
def PointsToRaw (b : BlockId) (o : Nat) (q : Frac) (bs : List MemByte) : PProp :=
  fun h => h = Heaplet.bytesSlice b o q bs

theorem bytesSlice_nil (b o : Nat) (q : Frac) :
    Heaplet.bytesSlice b o q [] = Heaplet.empty := by
  apply Heaplet.ext
  · funext ⟨x, i⟩
    simp only [Heaplet.bytesSlice, Heaplet.empty, List.length_nil, Nat.add_zero]
    split
    · next h => omega
    · rfl
  · rfl
  · rfl

theorem PointsToRaw_nil (b o : Nat) (q : Frac) :
    PointsToRaw b o q [] ⊣⊢ pemp := by
  intro h; simp [PointsToRaw, pemp, bytesSlice_nil]

theorem bytesSlice_append_compat (b o : Nat) (q : Frac) (bs1 bs2 : List MemByte) :
    Heaplet.Compat (Heaplet.bytesSlice b o q bs1)
      (Heaplet.bytesSlice b (o + bs1.length) q bs2) := by
  refine ⟨?_, fun _ _ _ h => (by cases h), fun _ => .inl rfl⟩
  intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
  simp only [Heaplet.bytesSlice] at e1 e2
  split at e1
  · next h1 =>
    split at e2
    · next h2 => omega
    · cases e2
  · cases e1

private theorem bytesSlice_get {b o i : Nat} {q : Frac} {bs : List MemByte}
    (hlo : o ≤ i) (hhi : i < o + bs.length) :
    (Heaplet.bytesSlice b o q bs).bytes (b, i) = some (q, bs[i - o]'(by omega)) := by
  unfold Heaplet.bytesSlice
  dsimp only
  split
  · rfl
  · next h => exact absurd ⟨rfl, hlo, hhi⟩ h

private theorem bytesSlice_none {b o x i : Nat} {q : Frac} {bs : List MemByte}
    (h : ¬ (x = b ∧ o ≤ i ∧ i < o + bs.length)) :
    (Heaplet.bytesSlice b o q bs).bytes (x, i) = none := by
  unfold Heaplet.bytesSlice
  dsimp only
  split
  · next h' => exact absurd h' h
  · rfl

theorem bytesSlice_append_op (b o : Nat) (q : Frac) (bs1 bs2 : List MemByte) :
    Heaplet.op (Heaplet.bytesSlice b o q bs1)
      (Heaplet.bytesSlice b (o + bs1.length) q bs2) =
    Heaplet.bytesSlice b o q (bs1 ++ bs2) := by
  apply Heaplet.ext
  · funext ⟨x, i⟩
    simp only [Heaplet.op]
    by_cases h1 : x = b ∧ o ≤ i ∧ i < o + bs1.length
    · obtain ⟨rfl, hlo, hhi⟩ := h1
      have h2 : ¬ (x = x ∧ o + bs1.length ≤ i ∧ i < o + bs1.length + bs2.length) := by omega
      have hhi12 : i < o + (bs1 ++ bs2).length := by rw [List.length_append]; omega
      rw [bytesSlice_get hlo hhi, bytesSlice_none h2, bytesSlice_get hlo hhi12]
      dsimp only
      congr 1; congr 1
      exact (List.getElem_append_left (by omega)).symm
    · by_cases h2 : x = b ∧ o + bs1.length ≤ i ∧ i < o + bs1.length + bs2.length
      · obtain ⟨rfl, hlo2, hhi2⟩ := h2
        have hlo12 : o ≤ i := by omega
        have hhi12 : i < o + (bs1 ++ bs2).length := by rw [List.length_append]; omega
        rw [bytesSlice_none h1, bytesSlice_get hlo2 hhi2, bytesSlice_get hlo12 hhi12]
        dsimp only
        congr 1; congr 1
        have hge : bs1.length ≤ i - o := by omega
        rw [List.getElem_append_right hge]
        congr 1; omega
      · have h12 : ¬ (x = b ∧ o ≤ i ∧ i < o + (bs1 ++ bs2).length) := by
          rw [List.length_append]
          intro ⟨hxb, hlo, hhi⟩
          by_cases hmid : i < o + bs1.length
          · exact h1 ⟨hxb, hlo, hmid⟩
          · exact h2 ⟨hxb, by omega, by omega⟩
        rw [bytesSlice_none h1, bytesSlice_none h2, bytesSlice_none h12]
  · rfl
  · rfl

/-- Exact byte-slice splitting and merging. -/
theorem PointsToRaw_append (b o : Nat) (q : Frac) (bs1 bs2 : List MemByte) :
    PointsToRaw b o q (bs1 ++ bs2) ⊣⊢
      PointsToRaw b o q bs1 ∗ PointsToRaw b (o + bs1.length) q bs2 := by
  intro h
  constructor
  · rintro rfl
    exact ⟨_, _, bytesSlice_append_compat b o q bs1 bs2,
      (bytesSlice_append_op b o q bs1 bs2).symm, rfl, rfl⟩
  · rintro ⟨_, _, _, rfl, rfl, rfl⟩
    exact bytesSlice_append_op b o q bs1 bs2

theorem PointsToRaw_cons (b o : Nat) (q : Frac) (x : MemByte) (xs : List MemByte) :
    PointsToRaw b o q (x :: xs) ⊣⊢ PointsToRaw b o q [x] ∗ PointsToRaw b (o + 1) q xs :=
  PointsToRaw_append b o q [x] xs

theorem bytesSlice_frac_compat {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (b o : Nat) (bs : List MemByte) :
    Heaplet.Compat (Heaplet.bytesSlice b o q1 bs) (Heaplet.bytesSlice b o q2 bs) := by
  refine ⟨?_, fun _ _ _ h => (by cases h), fun _ => .inl rfl⟩
  intro ⟨x, i⟩ qa va qb vb e1 e2
  by_cases h : x = b ∧ o ≤ i ∧ i < o + bs.length
  · obtain ⟨rfl, hlo, hhi⟩ := h
    rw [bytesSlice_get hlo hhi] at e1 e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨hc, rfl⟩
  · rw [bytesSlice_none h] at e1; cases e1

theorem bytesSlice_frac_op (q1 q2 : Frac) (b o : Nat) (bs : List MemByte) :
    Heaplet.op (Heaplet.bytesSlice b o q1 bs) (Heaplet.bytesSlice b o q2 bs) =
    Heaplet.bytesSlice b o (Frac.add q1 q2) bs := by
  apply Heaplet.ext
  · funext ⟨x, i⟩
    simp only [Heaplet.op]
    by_cases h : x = b ∧ o ≤ i ∧ i < o + bs.length
    · obtain ⟨rfl, hlo, hhi⟩ := h
      rw [bytesSlice_get hlo hhi, bytesSlice_get hlo hhi, bytesSlice_get hlo hhi]
    · rw [bytesSlice_none h, bytesSlice_none h, bytesSlice_none h]
  · rfl
  · rfl

/-- Exact fractional permission splitting and merging on `PointsToRaw`. -/
theorem PointsToRaw_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (b o : Nat) (bs : List MemByte) :
    PointsToRaw b o (Frac.add q1 q2) bs ⊣⊢
      PointsToRaw b o q1 bs ∗ PointsToRaw b o q2 bs := by
  intro h
  constructor
  · rintro rfl
    exact ⟨_, _, bytesSlice_frac_compat hc b o bs, (bytesSlice_frac_op q1 q2 b o bs).symm, rfl, rfl⟩
  · rintro ⟨_, _, _, rfl, rfl, rfl⟩
    exact bytesSlice_frac_op q1 q2 b o bs

theorem PointsToRaw_frac_split (b o : Nat) (q : Frac) (bs : List MemByte) :
    PointsToRaw b o q bs ⊣⊢
      PointsToRaw b o (Frac.split q).1 bs ∗ PointsToRaw b o (Frac.split q).2 bs := by
  have h := PointsToRaw_frac_add (Frac.split_compat q) b o bs
  rwa [Frac.split_add q] at h

theorem PointsToRaw_frac_half (b o : Nat) (bs : List MemByte) :
    PointsToRaw b o Frac.full bs ⊣⊢
      PointsToRaw b o Frac.half bs ∗ PointsToRaw b o Frac.half bs := by
  have h := PointsToRaw_frac_add Frac.half_compat b o bs
  rwa [Frac.half_add_half] at h

/-- Overlapping fractional byte slices at the same range must agree on their byte contents
and have compatible fractions (when non-empty). -/
theorem PointsToRaw_agree {b o : Nat} {q1 q2 : Frac} {bs1 bs2 : List MemByte}
    (hlen : bs1.length = bs2.length) :
    PointsToRaw b o q1 bs1 ∗ PointsToRaw b o q2 bs2 ⊢
      ⌜bs1 = bs2 ∧ (0 < bs1.length → Frac.Compat q1 q2)⌝ ∗
        PointsToRaw b o (Frac.add q1 q2) bs1 := by
  rintro _ ⟨h1, h2, hc, rfl, rfl, rfl⟩
  have hEq : bs1 = bs2 := by
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have e1 : (Heaplet.bytesSlice b o q1 bs1).bytes (b, o + i) = some (q1, bs1[i]) := by
      rw [bytesSlice_get (by omega) (by omega)]
      congr 1; congr 1; simp [Nat.add_sub_cancel_left]
    have e2 : (Heaplet.bytesSlice b o q2 bs2).bytes (b, o + i) = some (q2, bs2[i]) := by
      rw [bytesSlice_get (by omega) (by omega)]
      congr 1; congr 1; simp [Nat.add_sub_cancel_left]
    exact (hc.1 (b, o + i) q1 bs1[i] q2 bs2[i] e1 e2).2
  subst hEq
  have hCompat : 0 < bs1.length → Frac.Compat q1 q2 := fun hpos => by
    have e1 : (Heaplet.bytesSlice b o q1 bs1).bytes (b, o) = some (q1, bs1[0]) := by
      rw [bytesSlice_get (Nat.le_refl _) (by omega)]
      congr 1; congr 1; simp
    have e2 : (Heaplet.bytesSlice b o q2 bs1).bytes (b, o) = some (q2, bs1[0]) := by
      rw [bytesSlice_get (Nat.le_refl _) (by omega)]
      congr 1; congr 1; simp
    exact (hc.1 (b, o) q1 bs1[0] q2 bs1[0] e1 e2).1
  refine ⟨Heaplet.empty, Heaplet.bytesSlice b o (Frac.add q1 q2) bs1,
    Heaplet.compat_empty_left _, ?_, ⟨⟨rfl, hCompat⟩, rfl⟩, rfl⟩
  rw [Heaplet.op_empty_left, bytesSlice_frac_op]

/-! ### Concrete `PCMSt` Transitions on `PointsToRaw` -/

private theorem int64_ofInt_nat_eq {o : Nat} (ho : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  rw [ptrDiffLimit_val] at ho
  exact int64_ofInt_toInt (by omega) (by omega)

/-- Concrete `readBytes` on a non-empty `PointsToRaw` slice works with ANY fraction `q`! -/
theorem PCMSt.readBytes {m : Mem} {b o : Nat} {q : Frac} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRaw b o q bs ∗ R) F)
    (hne : 0 < bs.length) :
    m.readBytes b (Int64.ofInt (o : Int)) bs.length = some bs := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, rfl, _⟩, hH⟩ := hs
  have e0 : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]) := by
    rw [bytesSlice_get (Nat.le_refl _) (by omega)]
    congr 1; congr 1; simp
  obtain ⟨blk, _, hlt, _⟩ := (hH.drop_right hc12).byte e0
  have hoLt : o < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_eq hoLt
  have hH1 := hH.drop_right hc12
  refine hH1.readBytes (by omega) hne ?_
  intro i hi
  have hbase : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hoff]; omega
  rw [hbase]
  refine ⟨q, ?_⟩
  rw [bytesSlice_get (by omega) (by omega)]
  congr 1; congr 1; simp [Nat.add_sub_cancel_left]

/-- Concrete `writeBytes` on a non-empty `PointsToRaw` slice updates ONLY `[o, o + bs.length)`
and automatically frames all other assertions `R` (including sibling fields/slices of the SAME block `b`)! -/
theorem PCMSt.writeBytes {m : Mem} {b o : Nat} {bm : BlockMeta}
    {bs bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) F)
    (hrw : bm.perm = .rw)
    (hlen : bs'.length = bs.length)
    (hne : 0 < bs'.length) :
    ∃ m', m.writeBytes b (Int64.ofInt (o : Int)) bs' = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs' ∗ R) F := by
  obtain ⟨_, ⟨hM, hBR, hcM, rfl, rfl, hB, hR, hcBR, rfl, rfl, hr⟩, hH⟩ := hs
  have e0 : (Heaplet.bytesSlice b o Frac.full bs).bytes (b, o) = some (Frac.full, bs[0]'(by omega)) := by
    rw [bytesSlice_get (Nat.le_refl _) (by omega)]
    congr 1; congr 1; simp
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o Frac.full bs) (Heaplet.op hR F) :=
    (hH.drop_left hcM).assoc_in hcBR
  obtain ⟨blk, _, hlt, _⟩ := hHB.byte e0
  have hoLt : o < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_eq hoLt
  have hbase : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hoff]; omega
  have hH_MB_R : Heaplet.Holds m
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs))
      (Heaplet.op hR F) := by
    have ⟨_, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
    rw [← Heaplet.op_assoc] at hH
    exact hH.assoc_in hcMBR
  have hmeta : (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs)).blockMeta b =
      some bm := by
    simp [Heaplet.op, Heaplet.metaOnly]
  have hfull : ∀ i < bs'.length, ∃ old,
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs)).bytes
        (b, (Int64.ofInt (o : Int)).toInt.toNat + i) = some (Frac.full, old) := by
    intro i hi
    rw [hbase]
    refine ⟨bs[i]'(by omega), ?_⟩
    simp only [Heaplet.op, Heaplet.metaOnly]
    rw [bytesSlice_get (by omega) (by omega)]
    congr 1; congr 1; simp [Nat.add_sub_cancel_left]
  obtain ⟨m', hwb, hH'⟩ := hH_MB_R.writeBytes hmeta hrw (by omega) hne hfull
  have hUpd : Heaplet.updateBytes
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs))
      b (Int64.ofInt (o : Int)).toInt.toNat bs' =
      Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs') := by
    rw [hbase]
    apply Heaplet.ext
    · funext ⟨x, i⟩
      simp only [Heaplet.updateBytes, Heaplet.op, Heaplet.metaOnly]
      by_cases hi : x = b ∧ o ≤ i ∧ i < o + bs'.length
      · obtain ⟨rfl, hlo, hhi⟩ := hi
        rw [bytesSlice_get hlo hhi]
        split
        · rfl
        · next h => exact absurd ⟨rfl, hlo, hhi⟩ h
      · have hi0 : ¬ (x = b ∧ o ≤ i ∧ i < o + bs.length) := fun ⟨h1, h2, h3⟩ => hi ⟨h1, h2, hlen ▸ h3⟩
        rw [bytesSlice_none hi0, bytesSlice_none hi]
        split
        · next h => exact absurd h hi
        · rfl
    · rfl
    · rfl
  rw [hUpd] at hH'
  have hcRF : Heaplet.Compat hR F := (Heaplet.compat_op_left hcBR (Heaplet.compat_op_left hcM hH.1).1).1
  obtain ⟨hH_all, hcMB_R⟩ := hH'.assoc_out hcRF
  have hcMB' : Heaplet.Compat (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o Frac.full bs') :=
    ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ => .inl rfl⟩
  obtain ⟨hcBR', hcM'⟩ := Heaplet.compat_op_left hcMB' hcMB_R
  rw [Heaplet.op_assoc] at hH_all
  exact ⟨m', hwb, _, ⟨Heaplet.metaOnly b bm,
    Heaplet.op (Heaplet.bytesSlice b o Frac.full bs') hR,
    hcM', rfl, rfl, _, _, hcBR', rfl, rfl, hr⟩, hH_all⟩

/-- Concrete allocation yields `Dealloc ∗ BlockInfo ∗ PointsToRaw` for the new block. -/
theorem PCMSt.alloc {m : Mem} {P : PProp} {F : Heaplet}
    (hs : PCMSt m P F)
    (size align : Nat) (perm : Machine.Perm) (kind : AllocKind)
    (baseAddr : UInt64) (init : Nat → MemByte)
    (hsz : size < ptrDiffLimit) (hal : 0 < align) (hba : baseAddr.toNat % align = 0) :
    let res := m.alloc size align perm kind baseAddr init hsz hal hba
    let bid := res.1
    let m' := res.2
    let bm : BlockMeta := ⟨size, align, perm, kind, baseAddr⟩
    let initList := (List.range size).map init
    PCMSt m' (Dealloc bid size kind ∗ BlockInfo bid bm ∗ PointsToRaw bid 0 Frac.full initList ∗ P) F := by
  intro res bid m' bm initList
  obtain ⟨h, hP, hH⟩ := hs
  obtain ⟨hcNew, hH'⟩ := hH.alloc size align perm kind baseAddr init hsz hal hba
  have hcMB : Heaplet.Compat (Heaplet.metaOnly bid bm) (Heaplet.bytesSlice bid 0 Frac.full initList) :=
    ⟨fun _ _ _ _ _ h1 => (by cases h1), fun _ _ _ _ h2 => (by cases h2), fun _ => .inl rfl⟩
  have hcDMB : Heaplet.Compat (Heaplet.deallocOnly bid size kind)
      (Heaplet.op (Heaplet.metaOnly bid bm) (Heaplet.bytesSlice bid 0 Frac.full initList)) :=
    ⟨fun _ _ _ _ _ h1 => (by cases h1), fun _ _ _ h1 => (by cases h1),
      fun _ => .inr rfl⟩
  have ⟨hcMB_h, hcD_MBh⟩ := Heaplet.compat_op_left hcDMB hcNew
  have ⟨hcB_h, hcM_Bh⟩ := Heaplet.compat_op_left hcMB hcMB_h
  rw [Heaplet.op_assoc] at hcD_MBh
  refine ⟨Heaplet.op (Heaplet.deallocOnly bid size kind)
      (Heaplet.op (Heaplet.metaOnly bid bm) (Heaplet.op (Heaplet.bytesSlice bid 0 Frac.full initList) h)),
      ?_, ?_⟩
  · exact ⟨Heaplet.deallocOnly bid size kind,
      Heaplet.op (Heaplet.metaOnly bid bm) (Heaplet.op (Heaplet.bytesSlice bid 0 Frac.full initList) h),
      hcD_MBh, rfl, rfl,
      ⟨Heaplet.metaOnly bid bm, Heaplet.op (Heaplet.bytesSlice bid 0 Frac.full initList) h,
        hcM_Bh, rfl, rfl,
        ⟨Heaplet.bytesSlice bid 0 Frac.full initList, h, hcB_h, rfl, rfl, hP⟩⟩⟩
  · simpa only [Heaplet.op_assoc] using hH'

/-- Concrete heap deallocation (`free`) consumes `Dealloc b sz .heap ∗ PointsToRaw b 0 full bs`. -/
theorem PCMSt.free {m : Mem} {b sz : Nat} {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .heap ∗ PointsToRaw b 0 Frac.full bs ∗ R) F)
    (hlen : bs.length = sz) :
    ∃ m', m.free b = some m' ∧ PCMSt m' R F := by
  obtain ⟨_, ⟨hD, hBR, hcD, rfl, rfl, hB, hR, hcBR, rfl, rfl, hr⟩, hH⟩ := hs
  have ⟨_, hcDB_R⟩ := Heaplet.compat_op_right hcBR hcD
  rw [← Heaplet.op_assoc] at hH
  have hdealloc : (Heaplet.op (Heaplet.deallocOnly b sz .heap)
      (Heaplet.bytesSlice b 0 Frac.full bs)).dealloc b = some (sz, .heap) := by
    simp [Heaplet.op, Heaplet.deallocOnly]
  have hfull : ∀ o < sz, ∃ v,
      (Heaplet.op (Heaplet.deallocOnly b sz .heap) (Heaplet.bytesSlice b 0 Frac.full bs)).bytes (b, o) =
        some (Frac.full, v) := by
    intro o ho
    refine ⟨bs[o]'(by omega), ?_⟩
    simp only [Heaplet.op, Heaplet.deallocOnly]
    exact bytesSlice_get (Nat.zero_le _) (by omega)
  obtain ⟨m', hf, hH'⟩ := hH.free hcDB_R hdealloc hfull
  exact ⟨m', hf, hR, hr, hH'⟩

/-- Concrete stack deallocation (`freeStack [b]`) consumes `Dealloc b sz .stack ∗ PointsToRaw b 0 full bs`. -/
theorem PCMSt.freeStack {m : Mem} {b sz : Nat} {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full bs ∗ R) F)
    (hlen : bs.length = sz) :
    PCMSt (m.freeStack [b]) R F := by
  obtain ⟨_, ⟨hD, hBR, hcD, rfl, rfl, hB, hR, hcBR, rfl, rfl, hr⟩, hH⟩ := hs
  have ⟨_, hcDB_R⟩ := Heaplet.compat_op_right hcBR hcD
  rw [← Heaplet.op_assoc] at hH
  have hdealloc : (Heaplet.op (Heaplet.deallocOnly b sz .stack)
      (Heaplet.bytesSlice b 0 Frac.full bs)).dealloc b = some (sz, .stack) := by
    simp [Heaplet.op, Heaplet.deallocOnly]
  have hfull : ∀ o < sz, ∃ v,
      (Heaplet.op (Heaplet.deallocOnly b sz .stack) (Heaplet.bytesSlice b 0 Frac.full bs)).bytes (b, o) =
        some (Frac.full, v) := by
    intro o ho
    refine ⟨bs[o]'(by omega), ?_⟩
    simp only [Heaplet.op, Heaplet.deallocOnly]
    exact bytesSlice_get (Nat.zero_le _) (by omega)
  exact ⟨hR, hr, hH.freeStack hcDB_R hdealloc hfull⟩

/-! ## 3. Uninitialized Byte Slices (`UninitFrac`, `Uninit`) -/

/-- Fractional uninitialized / arbitrary-byte slice of length `n` starting at `(b, o)`. -/
def UninitFrac (b : BlockId) (o : Nat) (q : Frac) (n : Nat) : PProp :=
  pexists fun bs : List MemByte => ⌜bs.length = n⌝ ∗ PointsToRaw b o q bs

/-- Full-ownership uninitialized byte slice of length `n` starting at `(b, o)`. -/
abbrev Uninit (b : BlockId) (o : Nat) (n : Nat) : PProp :=
  UninitFrac b o Frac.full n

theorem UninitFrac_zero (b o : Nat) (q : Frac) : UninitFrac b o q 0 ⊣⊢ pemp := by
  apply Equiv.of_entails
  · refine pexists_elim fun bs => ppure_sep_left fun hlen => ?_
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact (PointsToRaw_nil b o q).mp
  · exact pexists_intro [] (psep_pure_intro_left rfl (PointsToRaw_nil b o q).mpr)

theorem Uninit_zero (b o : Nat) : Uninit b o 0 ⊣⊢ pemp :=
  UninitFrac_zero b o Frac.full

/-- Exact slice splitting and merging for `UninitFrac`. -/
theorem UninitFrac_add (b o : Nat) (q : Frac) (n1 n2 : Nat) :
    UninitFrac b o q (n1 + n2) ⊣⊢ UninitFrac b o q n1 ∗ UninitFrac b (o + n1) q n2 := by
  apply Equiv.of_entails
  · refine pexists_elim fun bs => ppure_sep_left fun hlen => ?_
    have hsplit : bs = bs.take n1 ++ bs.drop n1 := (List.take_append_drop n1 bs).symm
    have hlen1 : (bs.take n1).length = n1 := by simp [hlen]
    have hlen2 : (bs.drop n1).length = n2 := by simp [hlen]
    rw [hsplit]
    refine (PointsToRaw_append b o q (bs.take n1) (bs.drop n1)).mp.trans ?_
    rw [hlen1]
    exact psep_mono
      (pexists_intro (bs.take n1) (psep_pure_intro_left hlen1 (Entails.refl _)))
      (pexists_intro (bs.drop n1) (psep_pure_intro_left hlen2 (Entails.refl _)))
  · refine (psep_exists_left _ _).mp.trans (pexists_elim fun bs1 => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs2 => ?_)
    refine (psep_assoc ⌜bs1.length = n1⌝ _ _).mp.trans (ppure_sep_left fun h1 => ?_)
    refine (psep_left_comm _ ⌜bs2.length = n2⌝ _).mp.trans (ppure_sep_left fun h2 => ?_)
    refine pexists_intro (bs1 ++ bs2) (psep_pure_intro_left (by simp [h1, h2]) ?_)
    rw [← h1]
    exact (PointsToRaw_append b o q bs1 bs2).mpr

/-- Exact slice splitting and merging for `Uninit`. -/
theorem Uninit_add (b o n1 n2 : Nat) :
    Uninit b o (n1 + n2) ⊣⊢ Uninit b o n1 ∗ Uninit b (o + n1) n2 :=
  UninitFrac_add b o Frac.full n1 n2

/-- Exact fractional split/merge on `UninitFrac`. -/
theorem UninitFrac_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2) (b o n : Nat) :
    UninitFrac b o (Frac.add q1 q2) n ⊣⊢ UninitFrac b o q1 n ∗ UninitFrac b o q2 n := by
  apply Equiv.of_entails
  · refine pexists_elim fun bs => ppure_sep_left fun hlen => ?_
    exact (PointsToRaw_frac_add hc b o bs).mp.trans <|
      psep_mono
        (pexists_intro bs (psep_pure_intro_left hlen (Entails.refl _)))
        (pexists_intro bs (psep_pure_intro_left hlen (Entails.refl _)))
  · refine (psep_exists_left _ _).mp.trans (pexists_elim fun bs1 => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs2 => ?_)
    refine (psep_assoc ⌜bs1.length = n⌝ _ _).mp.trans (ppure_sep_left fun h1 => ?_)
    refine (psep_left_comm _ ⌜bs2.length = n⌝ _).mp.trans (ppure_sep_left fun h2 => ?_)
    refine (PointsToRaw_agree (h1.trans h2.symm)).trans (ppure_sep_left fun _ => ?_)
    exact pexists_intro bs1 (psep_pure_intro_left h1 (Entails.refl _))

/-- Downgrade initialized bytes to `Uninit` (forgetting concrete contents). -/
theorem PointsToRaw_to_Uninit (b o : Nat) (bs : List MemByte) :
    PointsToRaw b o Frac.full bs ⊢ Uninit b o bs.length :=
  pexists_intro bs (psep_pure_intro_left rfl (Entails.refl _))

/-- Unfold `Uninit` to obtain an existential byte list of length `n`. -/
theorem Uninit_to_PointsToRaw (b o n : Nat) :
    Uninit b o n ⊢ pexists fun bs => ⌜bs.length = n⌝ ∗ PointsToRaw b o Frac.full bs :=
  Entails.refl _

/-- Writing into an `Uninit` slice upgrades it to initialized `PointsToRaw`. -/
theorem PCMSt.writeBytes_uninit {m : Mem} {b o n : Nat} {bm : BlockMeta}
    {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o n ∗ R) F)
    (hrw : bm.perm = .rw)
    (hlen : bs'.length = n)
    (hne : 0 < bs'.length) :
    ∃ m', m.writeBytes b (Int64.ofInt (o : Int)) bs' = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs' ∗ R) F := by
  have hs1 : PCMSt m (pexists fun bs => BlockInfo b bm ∗ (⌜bs.length = n⌝ ∗ PointsToRaw b o Frac.full bs) ∗ R) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    exact (psep_exists_right _ _).mp
  obtain ⟨h, ⟨bs, h1⟩, hH⟩ := hs1
  have hs2 : PCMSt m (⌜bs.length = n⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R)) F := by
    refine ⟨h, ?_, hH⟩
    have hent : BlockInfo b bm ∗ (⌜bs.length = n⌝ ∗ PointsToRaw b o Frac.full bs) ∗ R ⊢
        ⌜bs.length = n⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) := by
      calc BlockInfo b bm ∗ (⌜bs.length = n⌝ ∗ PointsToRaw b o Frac.full bs) ∗ R
          ⊢ BlockInfo b bm ∗ ⌜bs.length = n⌝ ∗ (PointsToRaw b o Frac.full bs ∗ R) :=
              psep_mono_right (psep_assoc _ _ _).mp
        _ ⊢ ⌜bs.length = n⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) :=
              (psep_left_comm _ _ _).mp
    exact hent h h1
  obtain ⟨_, ⟨hP, hRest, _, rfl, ⟨hbsLen, rfl⟩, hBody⟩, hH2⟩ := hs2
  rw [Heaplet.op_empty_left] at hH2
  exact PCMSt.writeBytes ⟨hRest, hBody, hH2⟩ hrw (hlen.trans hbsLen.symm) hne

/-! ## 4. Typed Points-To (`PointsTo` / `data_at` / `field_at`) & Byte Reinterpretation -/

/-- Canonical little-endian LP64 byte encoding of a scalar value given its `ScalarKind`. -/
def encodeScalar? : ScalarKind → Val → Option (List MemByte)
  | .int k, .int k' bv => if h : k' = k then some (Mem.encodeInt k (h ▸ bv)) else none
  | .ptr, .null => some Mem.encodeNull
  | .ptr, .ptr pb poff origin => some (Mem.encodePtr pb poff origin)
  | .fn, .null => some Mem.encodeNull
  | .fn, .fnPtr sym => some (Mem.encodeFnPtr sym)
  | _, _ => none

/-- Canonical little-endian LP64 byte encoding of a scalar C value of type `ty`. -/
def encodeTyped? (ty : CTy) (v : Val) : Option (List MemByte) :=
  (scalarKind? ty).bind (encodeScalar? · v)

theorem encodeTyped?_unqual (ty : CTy) (v : Val) :
    encodeTyped? ty.unqual v = encodeTyped? ty v := by
  simp [encodeTyped?, scalarKind?_unqual]

theorem encodeTyped?_int (k : IntKind) (bv : BitVec k.bits) :
    encodeTyped? (.int k) (.int k bv) = some (Mem.encodeInt k bv) := by
  simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]

theorem encodeTyped?_length (tags : TypeEnv) {ty : CTy} {v : Val} {bs : List MemByte}
    (h : encodeTyped? ty v = some bs) :
    bs.length = sizeofTy tags ty ∧ 0 < bs.length := by
  unfold encodeTyped? at h
  cases hsk : scalarKind? ty with
  | none => rw [hsk] at h; cases h
  | some sk =>
    rw [hsk] at h
    simp only [Option.bind_some] at h
    have hsz := sizeofTy_scalar tags hsk
    have hpos := ScalarKind.bytes_pos sk
    cases sk with
    | int k =>
      cases v with
      | int k' bv =>
        simp only [encodeScalar?] at h
        split at h
        · next heq =>
          subst heq
          simp only [Option.some.injEq] at h
          subst h
          rw [encodeInt_length, hsz]
          exact ⟨rfl, hpos⟩
        · cases h
      | _ => cases h
    | ptr =>
      cases v with
      | null =>
        simp only [encodeScalar?, Option.some.injEq] at h; subst h
        rw [encodeNull_length, hsz]; exact ⟨rfl, hpos⟩
      | ptr pb poff origin =>
        simp only [encodeScalar?, Option.some.injEq] at h; subst h
        rw [encodePtr_length _ _ origin, hsz]; exact ⟨rfl, hpos⟩
      | _ => cases h
    | fn =>
      cases v with
      | null =>
        simp only [encodeScalar?, Option.some.injEq] at h; subst h
        rw [encodeNull_length, hsz]; exact ⟨rfl, hpos⟩
      | fnPtr sym =>
        simp only [encodeScalar?, Option.some.injEq] at h; subst h
        rw [encodeFnPtr_length, hsz]; exact ⟨rfl, hpos⟩
      | _ => cases h

/-- Typed points-to assertion (`p ↦{q}_ty v`, VST `data_at`/`field_at`):
bundles duplicable `BlockInfo` (alignment & bounds) with fractional `PointsToRaw`
holding the canonical LP64 byte encoding of `v`. -/
def PointsTo (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) (ty : CTy) (v : Val) : PProp :=
  pexists fun bm =>
    pexists fun bs =>
      ⌜encodeTyped? ty v = some bs ∧
       (bm.baseAddr.toNat + o) % alignofTy tags ty = 0 ∧
       o + bs.length ≤ bm.size⌝ ∗
      BlockInfo b bm ∗
      PointsToRaw b o q bs

/-- Exact fractional permission splitting and merging on typed `PointsTo`. -/
theorem PointsTo_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (tags : TypeEnv) (b o : Nat) (ty : CTy) (v : Val) :
    PointsTo tags b o (Frac.add q1 q2) ty v ⊣⊢
      PointsTo tags b o q1 ty v ∗ PointsTo tags b o q2 ty v := by
  apply Equiv.of_entails
  · refine pexists_elim fun bm => pexists_elim fun bs => ppure_sep_left fun hp => ?_
    refine (psep_mono (duplicable_dup (BlockInfo b bm)) (PointsToRaw_frac_add hc b o bs).mp).trans ?_
    have hrearr :
        (BlockInfo b bm ∗ BlockInfo b bm) ∗ (PointsToRaw b o q1 bs ∗ PointsToRaw b o q2 bs) ⊢
        (BlockInfo b bm ∗ PointsToRaw b o q1 bs) ∗ (BlockInfo b bm ∗ PointsToRaw b o q2 bs) := by
      calc (BlockInfo b bm ∗ BlockInfo b bm) ∗ (PointsToRaw b o q1 bs ∗ PointsToRaw b o q2 bs)
          ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ (PointsToRaw b o q1 bs ∗ PointsToRaw b o q2 bs)) :=
              (psep_assoc _ _ _).mp
        _ ⊢ BlockInfo b bm ∗ (PointsToRaw b o q1 bs ∗ (BlockInfo b bm ∗ PointsToRaw b o q2 bs)) :=
              psep_mono_right (psep_left_comm _ _ _).mp
        _ ⊢ (BlockInfo b bm ∗ PointsToRaw b o q1 bs) ∗ (BlockInfo b bm ∗ PointsToRaw b o q2 bs) :=
              (psep_assoc _ _ _).mpr
    refine hrearr.trans (psep_mono ?_ ?_)
    · exact pexists_intro bm (pexists_intro bs (psep_pure_intro_left hp (Entails.refl _)))
    · exact pexists_intro bm (pexists_intro bs (psep_pure_intro_left hp (Entails.refl _)))
  · refine (psep_exists_left _ _).mp.trans (pexists_elim fun bm1 => ?_)
    refine (psep_exists_left _ _).mp.trans (pexists_elim fun bs1 => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm2 => ?_)
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs2 => ?_)
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp1 => ?_)
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp2 => ?_)
    have hbs : bs1 = bs2 := Option.some.inj (hp1.1.symm.trans hp2.1)
    subst hbs
    have hrearr :
        (BlockInfo b bm1 ∗ PointsToRaw b o q1 bs1) ∗ (BlockInfo b bm2 ∗ PointsToRaw b o q2 bs1) ⊢
        (BlockInfo b bm1 ∗ BlockInfo b bm2) ∗ (PointsToRaw b o q1 bs1 ∗ PointsToRaw b o q2 bs1) := by
      calc (BlockInfo b bm1 ∗ PointsToRaw b o q1 bs1) ∗ (BlockInfo b bm2 ∗ PointsToRaw b o q2 bs1)
          ⊢ BlockInfo b bm1 ∗ (PointsToRaw b o q1 bs1 ∗ (BlockInfo b bm2 ∗ PointsToRaw b o q2 bs1)) :=
              (psep_assoc _ _ _).mp
        _ ⊢ BlockInfo b bm1 ∗ (BlockInfo b bm2 ∗ (PointsToRaw b o q1 bs1 ∗ PointsToRaw b o q2 bs1)) :=
              psep_mono_right (psep_left_comm _ _ _).mp
        _ ⊢ (BlockInfo b bm1 ∗ BlockInfo b bm2) ∗ (PointsToRaw b o q1 bs1 ∗ PointsToRaw b o q2 bs1) :=
              (psep_assoc _ _ _).mpr
    refine hrearr.trans ?_
    refine (psep_mono (BlockInfo_agree b bm1 bm2) (PointsToRaw_frac_add hc b o bs1).mpr).trans ?_
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
    exact pexists_intro bm1 (pexists_intro bs1 (psep_pure_intro_left hp1 (Entails.refl _)))

theorem PointsTo_frac_split (tags : TypeEnv) (b o : Nat) (q : Frac) (ty : CTy) (v : Val) :
    PointsTo tags b o q ty v ⊣⊢
      PointsTo tags b o (Frac.split q).1 ty v ∗ PointsTo tags b o (Frac.split q).2 ty v := by
  have h := PointsTo_frac_add (Frac.split_compat q) tags b o ty v
  rwa [Frac.split_add q] at h

theorem PointsTo_frac_half (tags : TypeEnv) (b o : Nat) (ty : CTy) (v : Val) :
    PointsTo tags b o Frac.full ty v ⊣⊢
      PointsTo tags b o Frac.half ty v ∗ PointsTo tags b o Frac.half ty v := by
  have h := PointsTo_frac_add Frac.half_compat tags b o ty v
  rwa [Frac.half_add_half] at h

/-- Convert raw bytes + `BlockInfo` into a typed `PointsTo`. -/
theorem PointsTo_of_raw {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {ty : CTy} {v : Val} {bs : List MemByte}
    (henc : encodeTyped? ty v = some bs)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q bs ⊢ PointsTo tags b o q ty v :=
  pexists_intro bm (pexists_intro bs (psep_pure_intro_left ⟨henc, hal, hbound⟩ (Entails.refl _)))

/-- Expose the underlying `BlockInfo` and raw bytes of a typed `PointsTo`. -/
theorem PointsTo_to_raw {tags : TypeEnv} {b o : Nat} {q : Frac}
    {ty : CTy} {v : Val} {bs : List MemByte}
    (henc : encodeTyped? ty v = some bs) :
    PointsTo tags b o q ty v ⊢
      pexists fun bm =>
        ⌜(bm.baseAddr.toNat + o) % alignofTy tags ty = 0 ∧ o + bs.length ≤ bm.size⌝ ∗
        BlockInfo b bm ∗ PointsToRaw b o q bs := by
  refine pexists_elim fun bm => pexists_elim fun bs' => ppure_sep_left fun hp => ?_
  have heq : bs' = bs := Option.some.inj (hp.1.symm.trans henc)
  subst heq
  exact pexists_intro bm (psep_pure_intro_left ⟨hp.2.1, hp.2.2⟩ (Entails.refl _))

/-- Bidirectional typed ↔ raw byte equivalence under a fixed `BlockInfo b bm`. -/
theorem PointsTo_iff_raw {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {ty : CTy} {v : Val} {bs : List MemByte}
    (henc : encodeTyped? ty v = some bs)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hbound : o + bs.length ≤ bm.size) :
    BlockInfo b bm ∗ PointsTo tags b o q ty v ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q bs := by
  apply Equiv.of_entails
  · refine (psep_mono_right (PointsTo_to_raw henc)).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine (psep_mono_left (BlockInfo_agree b bm bm')).trans ?_
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => Entails.refl _)
  · refine (psep_mono_left (duplicable_dup (BlockInfo b bm))).trans ?_
    refine (psep_assoc _ _ _).mp.trans ?_
    exact psep_mono_right (PointsTo_of_raw henc hal hbound)

/-! ### Concrete `readVal` & `writeVal` Rules on `PointsTo` -/

/-- Reading a typed `PointsTo` succeeds with ANY fraction `q` (read-only sharing!). -/
theorem PCMSt.readVal {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac}
    {ty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsTo tags b o q ty v ∗ R) F) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, ⟨bm, bs, hbody⟩, hr⟩, hH⟩ := hs
  obtain ⟨_, _, _, rfl, ⟨⟨henc, hal, hbound⟩, rfl⟩, hM, hB, hcMB, rfl, rfl, rfl⟩ := hbody
  rw [Heaplet.op_empty_left] at hc12 hH
  have ⟨_, hpos⟩ := encodeTyped?_length tags henc
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o q bs) (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op h2 F)) := by
    have hH1 := hH.assoc_in hc12
    rw [Heaplet.op_comm hcMB] at hH1
    exact hH1.assoc_in hcMB.symm
  have e0 : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]) := by
    rw [bytesSlice_get (Nat.le_refl _) (by omega)]
    congr 1; congr 1; simp
  obtain ⟨blk, hlive, hlt, _⟩ := hHB.byte e0
  have hoLt : o < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_eq hoLt
  have hbase : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hoff]; omega
  have hbmEq : BlockMeta.ofBlock blk = bm := by
    have hHM := (hH.assoc_in hc12).drop_right hcMB
    exact hHM.meta_eq (by simp [Heaplet.metaOnly]) hlive
  have hbaEq : blk.baseAddr = bm.baseAddr := by
    have := congrArg BlockMeta.baseAddr hbmEq; simpa [BlockMeta.ofBlock] using this
  have hread : m.readBytes b (Int64.ofInt (o : Int)) bs.length = some bs := by
    have hsRaw : PCMSt m (PointsToRaw b o q bs ∗ (BlockInfo b bm ∗ R)) F := by
      have hc12' : Heaplet.Compat (Heaplet.op (Heaplet.bytesSlice b o q bs) (Heaplet.metaOnly b bm)) h2 := by
        rw [Heaplet.op_comm hcMB.symm]; exact hc12
      have ⟨hcM2, hcB_M2⟩ := Heaplet.compat_op_left hcMB.symm hc12'
      refine ⟨Heaplet.op (Heaplet.bytesSlice b o q bs) (Heaplet.op (Heaplet.metaOnly b bm) h2), ?_, ?_⟩
      · exact ⟨Heaplet.bytesSlice b o q bs, Heaplet.op (Heaplet.metaOnly b bm) h2,
          hcB_M2, rfl, rfl, ⟨Heaplet.metaOnly b bm, h2, hcM2, rfl, rfl, hr⟩⟩
      · have hcomm : Heaplet.op (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b o q bs)) h2 =
            Heaplet.op (Heaplet.bytesSlice b o q bs) (Heaplet.op (Heaplet.metaOnly b bm) h2) := by
          rw [Heaplet.op_comm hcMB, Heaplet.op_assoc]
        rwa [← hcomm]
    exact PCMSt.readBytes hsRaw hpos
  rw [← readVal_unqual]
  unfold encodeTyped? at henc
  cases hsk : scalarKind? ty with
  | none => rw [hsk] at henc; cases henc
  | some sk =>
    rw [hsk] at henc
    simp only [Option.bind_some] at henc
    have halSc := alignofTy_scalar tags hsk
    rw [halSc] at hal
    have hAlign : Mem.isAligned blk (Int64.ofInt (o : Int)) sk.bytes = true := by
      rw [isAligned_iff]
      refine ⟨by omega, ScalarKind.bytes_pos sk, ?_⟩
      rw [hbase, hbaEq]; exact hal
    unfold scalarKind? at hsk
    cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
    · subst hsk
      cases v with
      | int k' bv =>
        simp only [encodeScalar?] at henc
        split at henc
        · next heqk =>
          subst heqk
          simp only [Option.some.injEq] at henc; subst henc
          rw [encodeInt_length] at hread
          unfold Sem.readVal
          simp only [CTy.unqual, CTy.intKind?, hlive, bind, Option.bind, pure]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) k'.align = true := hAlign
          simp only [hAl', guard_true, hread, decodeInt_encodeInt]
        · cases henc
      | _ => cases henc
    · subst hsk
      cases v with
      | null =>
        simp only [encodeScalar?, Option.some.injEq] at henc; subst henc
        rw [encodeNull_length] at hread
        unfold Sem.readVal
        simp only [CTy.unqual, hlive, bind, Option.bind, pure]
        have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
        simp only [hAl', guard_true, hread, decodePtr_encodeNull]
      | ptr pb poff origin =>
        simp only [encodeScalar?, Option.some.injEq] at henc; subst henc
        rw [encodePtr_length _ _ origin] at hread
        unfold Sem.readVal
        simp only [CTy.unqual, hlive, bind, Option.bind, pure]
        have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
        simp only [hAl', guard_true, hread, decodePtr_encodePtr _ _ origin]
      | _ => cases henc
    · rename_i tag u
      subst hsk
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte] at henc hAlign
        cases v with
        | int k' bv =>
          simp only [encodeScalar?] at henc
          split at henc
          · next heqk =>
            subst heqk
            simp only [Option.some.injEq] at henc; subst henc
            rw [encodeInt_length] at hread
            unfold Sem.readVal
            simp only [CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, hlive, bind, Option.bind, pure]
            have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.i32.align = true := hAlign
            simp only [hAl', guard_true, hread, decodeInt_encodeInt]
          · cases henc
        | _ => cases henc
      · simp only [↓reduceIte] at henc hAlign
        cases v with
        | int k' bv =>
          simp only [encodeScalar?] at henc
          split at henc
          · next heqk =>
            subst heqk
            simp only [Option.some.injEq] at henc; subst henc
            rw [encodeInt_length] at hread
            unfold Sem.readVal
            simp only [CTy.unqual, CTy.intKind?, ↓reduceIte, hlive, bind, Option.bind, pure]
            have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.u32.align = true := hAlign
            simp only [hAl', guard_true, hread, decodeInt_encodeInt]
          · cases henc
        | _ => cases henc
    · subst hsk
      cases v with
      | null =>
        simp only [encodeScalar?, Option.some.injEq] at henc; subst henc
        rw [encodeNull_length] at hread
        unfold Sem.readVal
        simp only [CTy.unqual, hlive, bind, Option.bind, pure]
        have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
        simp only [hAl', guard_true, hread, decodePtr_encodeNull]
      | fnPtr sym =>
        simp only [encodeScalar?, Option.some.injEq] at henc; subst henc
        rw [encodeFnPtr_length] at hread
        unfold Sem.readVal
        simp only [CTy.unqual, hlive, bind, Option.bind, pure]
        have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
        simp only [hAl', guard_true, hread, decodePtr_encodeFnPtr]
      | _ => cases henc

/-- Writing a typed `PointsTo` requires `Frac.full`, `bm.perm = .rw`, and non-`const` `ty`.
Updates ONLY the target scalar's bytes while framing ALL OTHER BYTES (including sibling fields
inside the same block `b`) untouched! -/
theorem PCMSt.writeVal {m : Mem} {tags : TypeEnv} {b o : Nat} {bm : BlockMeta}
    {ty : CTy} {v v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v ∗ R) F)
    (hrw : bm.perm = .rw)
    (hnc : ty.isConst = false)
    (henc' : encodeTyped? ty v' = some bs') :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) ty v' = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R) F := by
  have hs1 : PCMSt m (pexists fun bs =>
      ⌜encodeTyped? ty v = some bs ∧ (bm.baseAddr.toNat + o) % alignofTy tags ty = 0 ∧
        o + bs.length ≤ bm.size⌝ ∗
      BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ∗ R) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
    refine pexists_intro bs ?_
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine (psep_mono_left (BlockInfo_agree b bm bm')).trans ?_
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hbmEq => ?_)
    subst hbmEq
    exact psep_pure_intro_left hp (Entails.refl _)
  obtain ⟨_, ⟨bs, hP, hBody, _, rfl, ⟨⟨henc, hal, hbound⟩, rfl⟩, hBodyVal⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  have ⟨hlen, _⟩ := encodeTyped?_length tags henc
  have ⟨hlen', hpos'⟩ := encodeTyped?_length tags henc'
  have hlenEq : bs'.length = bs.length := hlen'.trans hlen.symm
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes ⟨hBody, hBodyVal, hH⟩ hrw hlenEq hpos'
  obtain ⟨_, hMB, hcM, rfl, rfl, hB, hR, hcBR, rfl, rfl, _⟩ := hBodyVal
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o Frac.full bs) (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hR F)) := by
    have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
    rw [← Heaplet.op_assoc] at hH
    have h1 := hH.assoc_in hcMBR
    rw [Heaplet.op_comm hcMB] at h1
    exact h1.assoc_in hcMB.symm
  have e0 : (Heaplet.bytesSlice b o Frac.full bs).bytes (b, o) = some (Frac.full, bs[0]'(by omega)) := by
    rw [bytesSlice_get (Nat.le_refl _) (by omega)]
    congr 1; congr 1; simp
  obtain ⟨blk, hlive, hlt, _⟩ := hHB.byte e0
  have hoLt : o < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_eq hoLt
  have hbase : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hoff]; omega
  have hbmEq : BlockMeta.ofBlock blk = bm := (hH.drop_right hcM).meta_eq (by simp [Heaplet.metaOnly]) hlive
  have hbaEq : blk.baseAddr = bm.baseAddr := by
    have := congrArg BlockMeta.baseAddr hbmEq; simpa [BlockMeta.ofBlock] using this
  have hwrite : Sem.writeVal m b (Int64.ofInt (o : Int)) ty v' = some m' := by
    rw [← writeVal_unqual hnc]
    unfold encodeTyped? at henc'
    cases hsk : scalarKind? ty with
    | none => rw [hsk] at henc'; cases henc'
    | some sk =>
      rw [hsk] at henc'
      simp only [Option.bind_some] at henc'
      have halSc := alignofTy_scalar tags hsk
      rw [halSc] at hal
      have hAlign : Mem.isAligned blk (Int64.ofInt (o : Int)) sk.bytes = true := by
        rw [isAligned_iff]
        refine ⟨by omega, ScalarKind.bytes_pos sk, ?_⟩
        rw [hbase, hbaEq]; exact hal
      unfold scalarKind? at hsk
      cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
      · subst hsk
        cases v' with
        | int k' bv =>
          simp only [encodeScalar?] at henc'
          split at henc'
          · next heqk =>
            subst heqk
            simp only [Option.some.injEq] at henc'; subst henc'
            unfold Sem.writeVal
            simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
              valAsInt?, bind, Option.bind]
            have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) k'.align = true := hAlign
            simp only [hAl', guard_true]
            have hbv : BitVec.ofInt k'.bits (if k'.signed then bv.toInt else (bv.toNat : Int)) = bv := by
              by_cases hsgn : k'.signed
              · simp [hsgn, BitVec.ofInt_toInt]
              · simp [hsgn]
            rw [hbv]; exact hwb
          · cases henc'
        | _ => cases henc'
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at henc'; subst henc'
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | ptr pb poff origin =>
          simp only [encodeScalar?, Option.some.injEq] at henc'; subst henc'
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases henc'
      · rename_i tag u
        subst hsk
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte] at henc' hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at henc'
            split at henc'
            · next heqk =>
              subst heqk
              simp only [Option.some.injEq] at henc'; subst henc'
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
                Bool.false_eq_true, ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.i32.align = true := hAlign
              simp only [hAl', guard_true]
              have hbv : BitVec.ofInt IntKind.i32.bits bv.toInt = bv := BitVec.ofInt_toInt
              simp only [IntKind.signed, ↓reduceIte, hbv]; exact hwb
            · cases henc'
          | _ => cases henc'
        · simp only [↓reduceIte] at henc' hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at henc'
            split at henc'
            · next heqk =>
              subst heqk
              simp only [Option.some.injEq] at henc'; subst henc'
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, CTy.intKind?,
                ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.u32.align = true := hAlign
              simp only [hAl', guard_true]
              simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hwb
            · cases henc'
          | _ => cases henc'
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at henc'; subst henc'
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | fnPtr sym =>
          simp only [encodeScalar?, Option.some.injEq] at henc'; subst henc'
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hlive, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases henc'
  refine ⟨m', hwrite, hs'.conseq ?_⟩
  calc BlockInfo b bm ∗ PointsToRaw b o Frac.full bs' ∗ R
      ⊢ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs') ∗ R := (psep_assoc _ _ _).mpr
    _ ⊢ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
        psep_mono_left (PointsTo_iff_raw henc' hal (hlenEq ▸ hbound)).mpr
    _ ⊢ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R := (psep_assoc _ _ _).mp

/-! ## 5. Concrete Byte Reinterpretation: Word-Braiding, Unions & `memset(0)` -/

private theorem div_256_add_mul {a k : Nat} (ha : a < 256) : (a + 256 * k) / 256 = k := by
  rw [Nat.add_mul_div_left a k (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem mod_256_add_mul {a k : Nat} (ha : a < 256) : (a + 256 * k) % 256 = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- Pack 4 little-endian bytes into a 32-bit unsigned word (`crc32_z` word-braiding idiom). -/
def packU32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

/-- Unpack a 32-bit word into its 4 little-endian bytes. -/
def unpackU32LE (w : BitVec 32) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (UInt8.ofNat (w.toNat % 256),
   UInt8.ofNat ((w.toNat >>> 8) % 256),
   UInt8.ofNat ((w.toNat >>> 16) % 256),
   UInt8.ofNat ((w.toNat >>> 24) % 256))

theorem encodeInt_u8_eq (u : UInt8) :
    Mem.encodeInt .u8 u.toBitVec = [.byte u] := by
  unfold Mem.encodeInt
  have hrange1 : List.range IntKind.u8.bytes = [0] := rfl
  rw [hrange1]
  change [MemByte.byte (UInt8.ofNat ((u.toNat >>> 0) % 256))] = [MemByte.byte u]
  congr 1; congr 1
  have hlt : u.toNat < 256 := u.toBitVec.isLt
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((u.toNat >>> 0) % 256) % 256 = u.toNat
  rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem encodeInt_u32_packU32LE (b0 b1 b2 b3 : UInt8) :
    Mem.encodeInt .u32 (packU32LE b0 b1 b2 b3) = [.byte b0, .byte b1, .byte b2, .byte b3] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  let N := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
  have hNlt : N < 2 ^ 32 := by dsimp only [N]; omega
  have hval : (packU32LE b0 b1 b2 b3).toNat = N := by
    unfold packU32LE; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt]
  have hsh8 : N >>> 8 = b1.toNat + 256 * (b2.toNat + 256 * b3.toNat) := by
    rw [Nat.shiftRight_eq_div_pow]; exact div_256_add_mul h0
  have hsh16 : N >>> 16 = b2.toNat + 256 * b3.toNat := by
    have hsplit : N >>> 16 = (N >>> 8) >>> 8 := (Nat.shiftRight_add N 8 8).symm
    rw [hsplit, hsh8, Nat.shiftRight_eq_div_pow]; exact div_256_add_mul h1
  have hsh24 : N >>> 24 = b3.toNat := by
    have hsplit : N >>> 24 = (N >>> 16) >>> 8 := (Nat.shiftRight_add N 16 8).symm
    rw [hsplit, hsh16, Nat.shiftRight_eq_div_pow]; exact div_256_add_mul h2
  have ofNat_toNat_u8 : ∀ (u : UInt8), UInt8.ofNat (u.toNat % 256) = u := fun u => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hu : u.toNat < 256 := u.toBitVec.isLt
    change (u.toNat % 256) % 256 = u.toNat
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu]
  have hrange4 : List.range IntKind.u32.bytes = [0, 1, 2, 3] := rfl
  unfold Mem.encodeInt
  rw [hrange4]
  change [MemByte.byte (UInt8.ofNat (((packU32LE b0 b1 b2 b3).toNat >>> 0) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32LE b0 b1 b2 b3).toNat >>> 8) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32LE b0 b1 b2 b3).toNat >>> 16) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32LE b0 b1 b2 b3).toNat >>> 24) % 256))] = _
  rw [hval, Nat.shiftRight_zero, hsh8, hsh16, hsh24]
  have e0 : UInt8.ofNat (N % 256) = b0 := by
    dsimp only [N]; rw [mod_256_add_mul h0]; rw [← Nat.mod_eq_of_lt h0]; exact ofNat_toNat_u8 b0
  have e1 : UInt8.ofNat ((b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) % 256) = b1 := by
    rw [mod_256_add_mul h1]; rw [← Nat.mod_eq_of_lt h1]; exact ofNat_toNat_u8 b1
  have e2 : UInt8.ofNat ((b2.toNat + 256 * b3.toNat) % 256) = b2 := by
    rw [mod_256_add_mul h2]; rw [← Nat.mod_eq_of_lt h2]; exact ofNat_toNat_u8 b2
  have e3 : UInt8.ofNat (b3.toNat % 256) = b3 := ofNat_toNat_u8 b3
  rw [e0, e1, e2, e3]

theorem packU32LE_unpackU32LE (w : BitVec 32) :
    let (b0, b1, b2, b3) := unpackU32LE w
    packU32LE b0 b1 b2 b3 = w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  apply BitVec.eq_of_toNat_eq
  dsimp only [unpackU32LE, packU32LE]
  have u8_mod : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
    change (x % 256) % 256 = x % 256
    exact Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))
  rw [BitVec.toNat_ofNat, u8_mod, u8_mod, u8_mod, u8_mod]
  have h1 : w.toNat >>> 8 = w.toNat / 256 := Nat.shiftRight_eq_div_pow w.toNat 8
  have h2 : w.toNat >>> 16 = (w.toNat / 256) / 256 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h3 : w.toNat >>> 24 = ((w.toNat / 256) / 256) / 256 := by
    rw [show (24 : Nat) = 16 + 8 from rfl, Nat.shiftRight_add, h2, Nat.shiftRight_eq_div_pow]
  have h3lt : ((w.toNat / 256) / 256) / 256 < 256 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hw
  rw [h1, h2, h3, Nat.mod_eq_of_lt h3lt]
  have s2 : (w.toNat / 256) / 256 % 256 + 256 * ((w.toNat / 256) / 256 / 256) = (w.toNat / 256) / 256 := by
    rw [Nat.add_comm]; exact Nat.div_add_mod ((w.toNat / 256) / 256) 256
  have s1 : (w.toNat / 256) % 256 + 256 * ((w.toNat / 256) / 256) = w.toNat / 256 := by
    rw [Nat.add_comm]; exact Nat.div_add_mod (w.toNat / 256) 256
  have s0 : w.toNat % 256 + 256 * (w.toNat / 256) = w.toNat := by
    rw [Nat.add_comm]; exact Nat.div_add_mod w.toNat 256
  rw [s2, s1, s0, Nat.mod_eq_of_lt hw]

/-- Bidirectional word-braiding / type-punning (`4 × u8 ⊣⊢ 1 × u32`, `crc32_z` idiom). -/
theorem PointsTo_u8x4_iff_u32 {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size)
    (b0 b1 b2 b3 : UInt8) :
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ∗
      PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
      PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
      PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec)
    ⊣⊢
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u32) (.int .u32 (packU32LE b0 b1 b2 b3)) := by
  have h1 : ∀ u : UInt8, encodeTyped? (.int .u8) (.int .u8 u.toBitVec) = some [.byte u] := fun u => by
    rw [encodeTyped?_int .u8 u.toBitVec, encodeInt_u8_eq]
  have hu32 : encodeTyped? (.int .u32) (.int .u32 (packU32LE b0 b1 b2 b3)) =
      some [.byte b0, .byte b1, .byte b2, .byte b3] := by
    rw [encodeTyped?_int .u32 (packU32LE b0 b1 b2 b3), encodeInt_u32_packU32LE]
  have hal1 : ∀ k, (bm.baseAddr.toNat + k) % alignofTy tags (.int .u8) = 0 := fun k => by
    have : alignofTy tags (.int .u8) = 1 := by
      have := alignofTy_scalar tags (ty := .int .u8) (sk := .int .u8) rfl; simpa [ScalarKind.bytes, IntKind.bytes, IntKind.bits] using this
    rw [this]; exact Nat.mod_one _
  have hal4 : (bm.baseAddr.toNat + o) % alignofTy tags (.int .u32) = 0 := by
    have : alignofTy tags (.int .u32) = 4 := by
      have := alignofTy_scalar tags (ty := .int .u32) (sk := .int .u32) rfl; simpa [ScalarKind.bytes, IntKind.bytes, IntKind.bits] using this
    rw [this]; exact hal
  have hraw : PointsToRaw b o q [.byte b0, .byte b1, .byte b2, .byte b3] ⊣⊢
      PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
      PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] := by
    calc PointsToRaw b o q ([.byte b0] ++ [.byte b1, .byte b2, .byte b3])
        ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q ([.byte b1] ++ [.byte b2, .byte b3]) :=
            PointsToRaw_append b o q [.byte b0] [.byte b1, .byte b2, .byte b3]
      _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
            PointsToRaw b (o + 2) q ([.byte b2] ++ [.byte b3]) :=
            psep_congr (Equiv.refl _) (PointsToRaw_append b (o + 1) q [.byte b1] [.byte b2, .byte b3])
      _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
            PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] :=
            psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _) (PointsToRaw_append b (o + 2) q [.byte b2] [.byte b3]))
  have step (k : Nat) (u : UInt8) (hk : k + 1 ≤ bm.size) (R : PProp) :
      BlockInfo b bm ∗ PointsTo tags b k q (.int .u8) (.int .u8 u.toBitVec) ∗ R ⊣⊢
      BlockInfo b bm ∗ PointsToRaw b k q [.byte u] ∗ R := by
    calc BlockInfo b bm ∗ PointsTo tags b k q (.int .u8) (.int .u8 u.toBitVec) ∗ R
        ⊣⊢ (BlockInfo b bm ∗ PointsTo tags b k q (.int .u8) (.int .u8 u.toBitVec)) ∗ R :=
            (psep_assoc _ _ _).symm
      _ ⊣⊢ (BlockInfo b bm ∗ PointsToRaw b k q [.byte u]) ∗ R :=
            psep_congr (PointsTo_iff_raw (h1 u) (hal1 k) (by simpa using hk)) (Equiv.refl R)
      _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b k q [.byte u] ∗ R := psep_assoc _ _ _
  calc BlockInfo b bm ∗
        PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ∗
        PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
        PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
        PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec)
      ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q [.byte b0] ∗
          PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
          PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) := step o b0 (by omega) _
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ BlockInfo b bm ∗
          PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
          PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) := psep_left_comm _ _ _
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ BlockInfo b bm ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
          PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) :=
          psep_congr (Equiv.refl _) (step (o + 1) b1 (by omega) _)
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗ BlockInfo b bm ∗
          PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) :=
          psep_congr (Equiv.refl _) (psep_left_comm _ _ _)
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
          BlockInfo b bm ∗ PointsToRaw b (o + 2) q [.byte b2] ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) :=
          psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _) (step (o + 2) b2 (by omega) _))
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
          PointsToRaw b (o + 2) q [.byte b2] ∗ BlockInfo b bm ∗
          PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) :=
          psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _) (psep_left_comm _ _ _))
    _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
          PointsToRaw b (o + 2) q [.byte b2] ∗ BlockInfo b bm ∗ PointsToRaw b (o + 3) q [.byte b3] :=
          psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _)
            (PointsTo_iff_raw (h1 b3) (hal1 (o + 3)) (by simpa using (by omega : o + 3 + 1 ≤ bm.size)))))
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
          PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] := by
          calc PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
                PointsToRaw b (o + 2) q [.byte b2] ∗ BlockInfo b bm ∗ PointsToRaw b (o + 3) q [.byte b3]
              ⊣⊢ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
                  BlockInfo b bm ∗ PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] :=
                  psep_congr (Equiv.refl _) (psep_congr (Equiv.refl _) (psep_left_comm _ _ _))
            _ ⊣⊢ PointsToRaw b o q [.byte b0] ∗ BlockInfo b bm ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
                  PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] :=
                  psep_congr (Equiv.refl _) (psep_left_comm _ _ _)
            _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q [.byte b0] ∗ PointsToRaw b (o + 1) q [.byte b1] ∗
                  PointsToRaw b (o + 2) q [.byte b2] ∗ PointsToRaw b (o + 3) q [.byte b3] :=
                  psep_left_comm _ _ _
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q [.byte b0, .byte b1, .byte b2, .byte b3] :=
          psep_congr (Equiv.refl _) hraw.symm
    _ ⊣⊢ BlockInfo b bm ∗ PointsTo tags b o q (.int .u32) (.int .u32 (packU32LE b0 b1 b2 b3)) :=
          (PointsTo_iff_raw hu32 hal4 (by simpa using hbound)).symm

/-- Converse word-braiding form starting from any `w : BitVec 32`. -/
theorem PointsTo_u32_iff_u8x4 {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size)
    (w : BitVec 32) :
    let (b0, b1, b2, b3) := unpackU32LE w
    BlockInfo b bm ∗ PointsTo tags b o q (.int .u32) (.int .u32 w) ⊣⊢
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u8) (.int .u8 b0.toBitVec) ∗
      PointsTo tags b (o + 1) q (.int .u8) (.int .u8 b1.toBitVec) ∗
      PointsTo tags b (o + 2) q (.int .u8) (.int .u8 b2.toBitVec) ∗
      PointsTo tags b (o + 3) q (.int .u8) (.int .u8 b3.toBitVec) := by
  have hp := packU32LE_unpackU32LE w
  rcases h : unpackU32LE w with ⟨b0, b1, b2, b3⟩
  rw [h] at hp
  dsimp only at hp ⊢
  rw [← hp]
  exact (PointsTo_u8x4_iff_u32 hal hbound b0 b1 b2 b3).symm

/-- Union view switch between `u16` and `i16` (identical 2-byte LP64 representation). -/
theorem PointsTo_union_u16_iff_i16 (tags : TypeEnv) (b o : Nat) (q : Frac) (v : BitVec 16) :
    PointsTo tags b o q (.int .u16) (.int .u16 v) ⊣⊢
      PointsTo tags b o q (.int .i16) (.int .i16 v) := by
  have heq : encodeTyped? (.int .u16) (.int .u16 v) = encodeTyped? (.int .i16) (.int .i16 v) := by
    rw [encodeTyped?_int .u16 v, encodeTyped?_int .i16 v]; rfl
  have hal : alignofTy tags (.int .u16) = alignofTy tags (.int .i16) := by
    rw [alignofTy_scalar tags (ty := .int .u16) (sk := .int .u16) rfl,
        alignofTy_scalar tags (ty := .int .i16) (sk := .int .i16) rfl]
    rfl
  unfold PointsTo
  rw [heq, hal]
  exact Equiv.refl _

/-- Union view switch between `u32` and `i32` (identical 4-byte LP64 representation). -/
theorem PointsTo_union_u32_iff_i32 (tags : TypeEnv) (b o : Nat) (q : Frac) (v : BitVec 32) :
    PointsTo tags b o q (.int .u32) (.int .u32 v) ⊣⊢
      PointsTo tags b o q (.int .i32) (.int .i32 v) := by
  have heq : encodeTyped? (.int .u32) (.int .u32 v) = encodeTyped? (.int .i32) (.int .i32 v) := by
    rw [encodeTyped?_int .u32 v, encodeTyped?_int .i32 v]; rfl
  have hal : alignofTy tags (.int .u32) = alignofTy tags (.int .i32) := by
    rw [alignofTy_scalar tags (ty := .int .u32) (sk := .int .u32) rfl,
        alignofTy_scalar tags (ty := .int .i32) (sk := .int .i32) rfl]
    rfl
  unfold PointsTo
  rw [heq, hal]
  exact Equiv.refl _

/-- Pack two little-endian `u16` halves (`lo`, `hi`) into a `u32` (`ct_data` union idiom). -/
def packU32FromU16 (lo hi : BitVec 16) : BitVec 32 :=
  BitVec.ofNat 32 (lo.toNat + 65536 * hi.toNat)

/-- Unpack a `u32` into `(lo, hi) : BitVec 16 × BitVec 16`. -/
def unpackU32ToU16 (w : BitVec 32) : BitVec 16 × BitVec 16 :=
  (BitVec.ofNat 16 (w.toNat % 65536), BitVec.ofNat 16 (w.toNat >>> 16))

theorem encodeInt_u32_packU32FromU16 (lo hi : BitVec 16) :
    Mem.encodeInt .u32 (packU32FromU16 lo hi) =
      Mem.encodeInt .u16 lo ++ Mem.encodeInt .u16 hi := by
  have hlo : lo.toNat < 65536 := lo.isLt
  have hhi : hi.toNat < 65536 := hi.isLt
  let N := lo.toNat + 65536 * hi.toNat
  have hNlt : N < 2 ^ 32 := by dsimp only [N]; omega
  have hval : (packU32FromU16 lo hi).toNat = N := by
    unfold packU32FromU16; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt]
  have hsh16 : N >>> 16 = hi.toNat := by
    rw [Nat.shiftRight_eq_div_pow]
    change (lo.toNat + 65536 * hi.toNat) / 65536 = hi.toNat
    rw [Nat.add_mul_div_left lo.toNat hi.toNat (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hsh24 : N >>> 24 = hi.toNat >>> 8 := by
    rw [show (24 : Nat) = 16 + 8 from rfl, Nat.shiftRight_add, hsh16]
  have hrange4 : List.range IntKind.u32.bytes = [0, 1, 2, 3] := rfl
  have hrange2 : List.range IntKind.u16.bytes = [0, 1] := rfl
  unfold Mem.encodeInt
  rw [hrange4, hrange2]
  change [MemByte.byte (UInt8.ofNat (((packU32FromU16 lo hi).toNat >>> 0) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32FromU16 lo hi).toNat >>> 8) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32FromU16 lo hi).toNat >>> 16) % 256)),
          MemByte.byte (UInt8.ofNat (((packU32FromU16 lo hi).toNat >>> 24) % 256))] =
         [MemByte.byte (UInt8.ofNat ((lo.toNat >>> 0) % 256)),
          MemByte.byte (UInt8.ofNat ((lo.toNat >>> 8) % 256)),
          MemByte.byte (UInt8.ofNat ((hi.toNat >>> 0) % 256)),
          MemByte.byte (UInt8.ofNat ((hi.toNat >>> 8) % 256))]
  rw [hval, Nat.shiftRight_zero, Nat.shiftRight_zero, Nat.shiftRight_zero, hsh16, hsh24]
  have e0 : N % 256 = lo.toNat % 256 := by
    dsimp only [N]
    rw [show (65536 : Nat) * hi.toNat = 256 * (256 * hi.toNat) by omega, Nat.add_mul_mod_self_left]
  have e1 : (N >>> 8) % 256 = (lo.toNat >>> 8) % 256 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    dsimp only [N]
    change (lo.toNat + 65536 * hi.toNat) / 256 % 256 = (lo.toNat / 256) % 256
    rw [show (65536 : Nat) * hi.toNat = 256 * (256 * hi.toNat) by omega,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
  rw [e0, e1]

theorem packU32FromU16_unpackU32ToU16 (w : BitVec 32) :
    let (lo, hi) := unpackU32ToU16 w
    packU32FromU16 lo hi = w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  apply BitVec.eq_of_toNat_eq
  dsimp only [unpackU32ToU16, packU32FromU16]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hmod1 : w.toNat % 65536 % 2 ^ 16 = w.toNat % 65536 :=
    Nat.mod_eq_of_lt (Nat.mod_lt w.toNat (by decide))
  have hdivlt : w.toNat / 2 ^ 16 < 2 ^ 16 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hw
  rw [hmod1, Nat.mod_eq_of_lt hdivlt]
  have hsum : w.toNat % 65536 + 65536 * (w.toNat / 65536) = w.toNat := by
    rw [Nat.add_comm]; exact Nat.div_add_mod w.toNat 65536
  change (w.toNat % 65536 + 65536 * (w.toNat / 65536)) % 2 ^ 32 = w.toNat
  rw [hsum, Nat.mod_eq_of_lt hw]

/-- Bidirectional union view switch `2 × u16 ⊣⊢ 1 × u32` (`ct_data` union idiom). -/
theorem PointsTo_union_u16x2_iff_u32 {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size)
    (lo hi : BitVec 16) :
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u16) (.int .u16 lo) ∗
      PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi)
    ⊣⊢
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u32) (.int .u32 (packU32FromU16 lo hi)) := by
  have hlo : encodeTyped? (.int .u16) (.int .u16 lo) = some (Mem.encodeInt .u16 lo) :=
    encodeTyped?_int .u16 lo
  have hhi : encodeTyped? (.int .u16) (.int .u16 hi) = some (Mem.encodeInt .u16 hi) :=
    encodeTyped?_int .u16 hi
  have hu32 : encodeTyped? (.int .u32) (.int .u32 (packU32FromU16 lo hi)) =
      some (Mem.encodeInt .u16 lo ++ Mem.encodeInt .u16 hi) := by
    rw [encodeTyped?_int .u32 (packU32FromU16 lo hi), encodeInt_u32_packU32FromU16]
  have hal2a : (bm.baseAddr.toNat + o) % alignofTy tags (.int .u16) = 0 := by
    have : alignofTy tags (.int .u16) = 2 := by
      have := alignofTy_scalar tags (ty := .int .u16) (sk := .int .u16) rfl
      simpa [ScalarKind.bytes, IntKind.bytes, IntKind.bits] using this
    rw [this]; omega
  have hal2b : (bm.baseAddr.toNat + (o + 2)) % alignofTy tags (.int .u16) = 0 := by
    have : alignofTy tags (.int .u16) = 2 := by
      have := alignofTy_scalar tags (ty := .int .u16) (sk := .int .u16) rfl
      simpa [ScalarKind.bytes, IntKind.bytes, IntKind.bits] using this
    rw [this]; omega
  have hal4 : (bm.baseAddr.toNat + o) % alignofTy tags (.int .u32) = 0 := by
    have : alignofTy tags (.int .u32) = 4 := by
      have := alignofTy_scalar tags (ty := .int .u32) (sk := .int .u32) rfl
      simpa [ScalarKind.bytes, IntKind.bytes, IntKind.bits] using this
    rw [this]; exact hal
  have hlenLo : (Mem.encodeInt .u16 lo).length = 2 := encodeInt_length .u16 lo
  have hlenHi : (Mem.encodeInt .u16 hi).length = 2 := encodeInt_length .u16 hi
  calc BlockInfo b bm ∗
        PointsTo tags b o q (.int .u16) (.int .u16 lo) ∗
        PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi)
      ⊣⊢ (BlockInfo b bm ∗ PointsTo tags b o q (.int .u16) (.int .u16 lo)) ∗
          PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi) := (psep_assoc _ _ _).symm
    _ ⊣⊢ (BlockInfo b bm ∗ PointsToRaw b o q (Mem.encodeInt .u16 lo)) ∗
          PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi) :=
          psep_congr (PointsTo_iff_raw hlo hal2a (by rw [hlenLo]; omega)) (Equiv.refl _)
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q (Mem.encodeInt .u16 lo) ∗
          PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi) := psep_assoc _ _ _
    _ ⊣⊢ PointsToRaw b o q (Mem.encodeInt .u16 lo) ∗ BlockInfo b bm ∗
          PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi) := psep_left_comm _ _ _
    _ ⊣⊢ PointsToRaw b o q (Mem.encodeInt .u16 lo) ∗ BlockInfo b bm ∗
          PointsToRaw b (o + 2) q (Mem.encodeInt .u16 hi) :=
          psep_congr (Equiv.refl _) (PointsTo_iff_raw hhi hal2b (by rw [hlenHi]; omega))
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q (Mem.encodeInt .u16 lo) ∗
          PointsToRaw b (o + 2) q (Mem.encodeInt .u16 hi) := psep_left_comm _ _ _
    _ ⊣⊢ BlockInfo b bm ∗ PointsToRaw b o q (Mem.encodeInt .u16 lo ++ Mem.encodeInt .u16 hi) := by
          have h := PointsToRaw_append b o q (Mem.encodeInt .u16 lo) (Mem.encodeInt .u16 hi)
          rw [hlenLo] at h
          exact psep_congr (Equiv.refl _) h.symm
    _ ⊣⊢ BlockInfo b bm ∗ PointsTo tags b o q (.int .u32) (.int .u32 (packU32FromU16 lo hi)) :=
          (PointsTo_iff_raw hu32 hal4 (by rw [List.length_append, hlenLo, hlenHi]; omega)).symm

theorem PointsTo_union_u32_iff_u16x2 {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    (hal : (bm.baseAddr.toNat + o) % 4 = 0)
    (hbound : o + 4 ≤ bm.size)
    (w : BitVec 32) :
    let (lo, hi) := unpackU32ToU16 w
    BlockInfo b bm ∗ PointsTo tags b o q (.int .u32) (.int .u32 w) ⊣⊢
    BlockInfo b bm ∗
      PointsTo tags b o q (.int .u16) (.int .u16 lo) ∗
      PointsTo tags b (o + 2) q (.int .u16) (.int .u16 hi) := by
  have hp := packU32FromU16_unpackU32ToU16 w
  rcases h : unpackU32ToU16 w with ⟨lo, hi⟩
  rw [h] at hp
  dsimp only at hp ⊢
  rw [← hp]
  exact (PointsTo_union_u16x2_iff_u32 hal hbound lo hi).symm

/-! ### `memset(0)` → Zero-Initialized Scalar -/

/-- Canonical all-zero value for any scalar C type (`0` for integers/enums, `.null` for pointers). -/
def zeroVal? (ty : CTy) : Option Val :=
  match scalarKind? ty with
  | some (.int k) => some (.int k 0)
  | some .ptr => some .null
  | some .fn => some .null
  | none => none

theorem encodeInt_zero (k : IntKind) :
    Mem.encodeInt k 0 = List.replicate k.bytes (.byte 0) := by
  apply List.ext_getElem
  · simp [Mem.encodeInt]
  · intro i hi1 _
    simp [Mem.encodeInt]

private theorem replicate_add {α : Type _} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem encodeTyped?_zero (tags : TypeEnv) {ty : CTy} {z : Val}
    (hz : zeroVal? ty = some z) :
    encodeTyped? ty z = some (List.replicate (sizeofTy tags ty) (.byte 0)) := by
  unfold zeroVal? at hz
  cases hsk : scalarKind? ty with
  | none => rw [hsk] at hz; cases hz
  | some sk =>
    rw [hsk] at hz
    have hsz := sizeofTy_scalar tags hsk
    rw [hsz]
    cases sk with
    | int k =>
      simp only [Option.some.injEq] at hz; subst hz
      unfold encodeTyped?
      rw [hsk]
      simp only [Option.bind_some, encodeScalar?, ↓reduceDIte, ScalarKind.bytes]
      exact congrArg some (encodeInt_zero k)
    | ptr =>
      simp only [Option.some.injEq] at hz; subst hz
      simp [encodeTyped?, hsk, encodeScalar?, Mem.encodeNull, ScalarKind.bytes]
    | fn =>
      simp only [Option.some.injEq] at hz; subst hz
      simp [encodeTyped?, hsk, encodeScalar?, Mem.encodeNull, ScalarKind.bytes]

/-- `memset(p, 0, sizeof(ty))` produces a zero-initialized typed scalar `PointsTo`. -/
theorem PointsToRaw_zero_to_PointsTo {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {ty : CTy} {z : Val}
    (hz : zeroVal? ty = some z)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hbound : o + sizeofTy tags ty ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q (List.replicate (sizeofTy tags ty) (.byte 0)) ⊢
      PointsTo tags b o q ty z :=
  PointsTo_of_raw (encodeTyped?_zero tags hz) hal (by simpa using hbound)

/-! ## 6. Contiguous Typed Arrays (`ArrayAt`) with Slice Split/Merge & Magic-Wand Borrow -/

/-- Contiguous typed array starting at arbitrary byte offset `o` inside block `b`. -/
def ArrayAt (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) (el : CTy) : List Val → PProp
  | [] => pemp
  | v :: rest => PointsTo tags b o q el v ∗ ArrayAt tags b (o + sizeofTy tags el) q el rest

@[simp] theorem ArrayAt_nil (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy) :
    ArrayAt tags b o q el [] = pemp := rfl

@[simp] theorem ArrayAt_cons (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy)
    (v : Val) (rest : List Val) :
    ArrayAt tags b o q el (v :: rest) =
      PointsTo tags b o q el v ∗ ArrayAt tags b (o + sizeofTy tags el) q el rest := rfl

theorem ArrayAt_singleton (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy) (v : Val) :
    ArrayAt tags b o q el [v] ⊣⊢ PointsTo tags b o q el v :=
  psep_emp_right _

/-- Exact slice splitting and merging on `ArrayAt`. -/
theorem ArrayAt_append (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy) (vs1 vs2 : List Val) :
    ArrayAt tags b o q el (vs1 ++ vs2) ⊣⊢
      ArrayAt tags b o q el vs1 ∗ ArrayAt tags b (o + vs1.length * sizeofTy tags el) q el vs2 := by
  induction vs1 generalizing o with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero, ArrayAt_nil]
    exact (psep_emp_left _).symm
  | cons v rest ih =>
    simp only [List.cons_append, List.length_cons, ArrayAt_cons]
    have hstep : o + sizeofTy tags el + rest.length * sizeofTy tags el =
        o + (rest.length + 1) * sizeofTy tags el := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc PointsTo tags b o q el v ∗ ArrayAt tags b (o + sizeofTy tags el) q el (rest ++ vs2)
        ⊣⊢ PointsTo tags b o q el v ∗
            (ArrayAt tags b (o + sizeofTy tags el) q el rest ∗
             ArrayAt tags b (o + sizeofTy tags el + rest.length * sizeofTy tags el) q el vs2) :=
            psep_congr (Equiv.refl _) (ih (o + sizeofTy tags el))
      _ ⊣⊢ (PointsTo tags b o q el v ∗ ArrayAt tags b (o + sizeofTy tags el) q el rest) ∗
            ArrayAt tags b (o + (rest.length + 1) * sizeofTy tags el) q el vs2 := by
            rw [hstep]; exact (psep_assoc _ _ _).symm

/-- Exact fractional permission splitting and merging on `ArrayAt`. -/
theorem ArrayAt_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (tags : TypeEnv) (b o : Nat) (el : CTy) (vs : List Val) :
    ArrayAt tags b o (Frac.add q1 q2) el vs ⊣⊢
      ArrayAt tags b o q1 el vs ∗ ArrayAt tags b o q2 el vs := by
  induction vs generalizing o with
  | nil => exact (psep_emp_left pemp).symm
  | cons v rest ih =>
    simp only [ArrayAt_cons]
    calc PointsTo tags b o (Frac.add q1 q2) el v ∗ ArrayAt tags b (o + sizeofTy tags el) (Frac.add q1 q2) el rest
        ⊣⊢ (PointsTo tags b o q1 el v ∗ PointsTo tags b o q2 el v) ∗
            (ArrayAt tags b (o + sizeofTy tags el) q1 el rest ∗
             ArrayAt tags b (o + sizeofTy tags el) q2 el rest) :=
            psep_congr (PointsTo_frac_add hc tags b o el v) (ih (o + sizeofTy tags el))
      _ ⊣⊢ PointsTo tags b o q1 el v ∗
            (PointsTo tags b o q2 el v ∗
              (ArrayAt tags b (o + sizeofTy tags el) q1 el rest ∗
               ArrayAt tags b (o + sizeofTy tags el) q2 el rest)) := psep_assoc _ _ _
      _ ⊣⊢ PointsTo tags b o q1 el v ∗
            (ArrayAt tags b (o + sizeofTy tags el) q1 el rest ∗
              (PointsTo tags b o q2 el v ∗
               ArrayAt tags b (o + sizeofTy tags el) q2 el rest)) :=
            psep_congr (Equiv.refl _) (psep_left_comm _ _ _)
      _ ⊣⊢ (PointsTo tags b o q1 el v ∗ ArrayAt tags b (o + sizeofTy tags el) q1 el rest) ∗
            (PointsTo tags b o q2 el v ∗ ArrayAt tags b (o + sizeofTy tags el) q2 el rest) :=
            (psep_assoc _ _ _).symm

theorem ArrayAt_frac_split (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy) (vs : List Val) :
    ArrayAt tags b o q el vs ⊣⊢
      ArrayAt tags b o (Frac.split q).1 el vs ∗ ArrayAt tags b o (Frac.split q).2 el vs := by
  have h := ArrayAt_frac_add (Frac.split_compat q) tags b o el vs
  rwa [Frac.split_add q] at h

theorem ArrayAt_frac_half (tags : TypeEnv) (b o : Nat) (el : CTy) (vs : List Val) :
    ArrayAt tags b o Frac.full el vs ⊣⊢
      ArrayAt tags b o Frac.half el vs ∗ ArrayAt tags b o Frac.half el vs := by
  have h := ArrayAt_frac_add Frac.half_compat tags b o el vs
  rwa [Frac.half_add_half] at h

/-- Element focus / magic-wand borrow for `ArrayAt`:
borrows element `i` as a standalone `PointsTo`, returning a `-∗` token that restores
the full array with `vs.set i v'` for any updated value `v'`. -/
theorem ArrayAt_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac} {el : CTy}
    {vs : List Val} {i : Nat} (hi : i < vs.length) :
    ArrayAt tags b o q el vs ⊢
      PointsTo tags b (o + i * sizeofTy tags el) q el vs[i] ∗
      pforall fun v' =>
        PointsTo tags b (o + i * sizeofTy tags el) q el v' -∗
        ArrayAt tags b o q el (vs.set i v') := by
  induction vs generalizing o i with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero, ArrayAt_cons]
      refine psep_mono_right (pforall_intro fun v' => pwand_intro ?_)
      exact (psep_comm _ _).mp
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ, ArrayAt_cons]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hidx : o + sizeofTy tags el + k * sizeofTy tags el =
          o + (k + 1) * sizeofTy tags el := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hsub := ih (o := o + sizeofTy tags el) hk
      rw [hidx] at hsub
      refine (psep_mono_right hsub).trans ?_
      refine (psep_left_comm _ _ _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm _ _).mp.trans ?_
      refine pforall_intro fun v' => pwand_intro ?_
      calc ((pforall fun w => PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el w -∗
              ArrayAt tags b (o + sizeofTy tags el) q el (rest.set k w)) ∗
            PointsTo tags b o q el v) ∗ PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el v'
          ⊢ (PointsTo tags b o q el v ∗
              pforall fun w => PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el w -∗
                ArrayAt tags b (o + sizeofTy tags el) q el (rest.set k w)) ∗
              PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el v' :=
              psep_mono_left (psep_comm _ _).mp
        _ ⊢ PointsTo tags b o q el v ∗
              ((pforall fun w => PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el w -∗
                  ArrayAt tags b (o + sizeofTy tags el) q el (rest.set k w)) ∗
                PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el v') :=
              (psep_assoc _ _ _).mp
        _ ⊢ PointsTo tags b o q el v ∗
              ((PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el v' -∗
                  ArrayAt tags b (o + sizeofTy tags el) q el (rest.set k v')) ∗
                PointsTo tags b (o + (k + 1) * sizeofTy tags el) q el v') :=
              psep_mono_right (psep_mono_left (pforall_elim v'))
        _ ⊢ PointsTo tags b o q el v ∗
              ArrayAt tags b (o + sizeofTy tags el) q el (rest.set k v') :=
              psep_mono_right (pwand_mp _ _)

/-- `memset(0)` over `n * sizeof(el)` bytes initializes an `ArrayAt` of `n` zeros. -/
theorem PointsToRaw_zero_to_ArrayAt {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {el : CTy} {z : Val} (n : Nat)
    (hz : zeroVal? el = some z)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags el = 0)
    (hdiv : alignofTy tags el ∣ sizeofTy tags el)
    (hbound : o + n * sizeofTy tags el ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q (List.replicate (n * sizeofTy tags el) (.byte 0)) ⊢
      BlockInfo b bm ∗ ArrayAt tags b o q el (List.replicate n z) := by
  induction n generalizing o with
  | zero =>
    simp only [Nat.zero_mul, List.replicate_zero, ArrayAt_nil]
    exact psep_mono_right (PointsToRaw_nil b o q).mp
  | succ k ih =>
    have hmul : (k + 1) * sizeofTy tags el = sizeofTy tags el + k * sizeofTy tags el := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, replicate_add]
    have halNext : (bm.baseAddr.toNat + (o + sizeofTy tags el)) % alignofTy tags el = 0 := by
      rcases hdiv with ⟨c, hc⟩
      have : bm.baseAddr.toNat + (o + sizeofTy tags el) =
          (bm.baseAddr.toNat + o) + alignofTy tags el * c := by omega
      rw [this, Nat.add_mul_mod_self_left]
      exact hal
    calc BlockInfo b bm ∗ PointsToRaw b o q
          (List.replicate (sizeofTy tags el) (.byte 0) ++
           List.replicate (k * sizeofTy tags el) (.byte 0))
        ⊢ BlockInfo b bm ∗
            (PointsToRaw b o q (List.replicate (sizeofTy tags el) (.byte 0)) ∗
             PointsToRaw b (o + sizeofTy tags el) q (List.replicate (k * sizeofTy tags el) (.byte 0))) := by
            have h := PointsToRaw_append b o q
              (List.replicate (sizeofTy tags el) (.byte 0))
              (List.replicate (k * sizeofTy tags el) (.byte 0))
            rw [List.length_replicate] at h
            exact psep_mono_right h.mp
      _ ⊢ (BlockInfo b bm ∗ BlockInfo b bm) ∗
            (PointsToRaw b o q (List.replicate (sizeofTy tags el) (.byte 0)) ∗
             PointsToRaw b (o + sizeofTy tags el) q (List.replicate (k * sizeofTy tags el) (.byte 0))) :=
            psep_mono_left (duplicable_dup (BlockInfo b bm))
      _ ⊢ (BlockInfo b bm ∗ PointsToRaw b o q (List.replicate (sizeofTy tags el) (.byte 0))) ∗
            (BlockInfo b bm ∗
             PointsToRaw b (o + sizeofTy tags el) q (List.replicate (k * sizeofTy tags el) (.byte 0))) := by
            calc (BlockInfo b bm ∗ BlockInfo b bm) ∗ _
                ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ _) := (psep_assoc _ _ _).mp
              _ ⊢ BlockInfo b bm ∗ (PointsToRaw b o q _ ∗ (BlockInfo b bm ∗ PointsToRaw b (o + sizeofTy tags el) q _)) :=
                  psep_mono_right (psep_left_comm _ _ _).mp
              _ ⊢ _ := (psep_assoc _ _ _).mpr
      _ ⊢ PointsTo tags b o q el z ∗
            (BlockInfo b bm ∗ ArrayAt tags b (o + sizeofTy tags el) q el (List.replicate k z)) :=
            psep_mono
              (PointsToRaw_zero_to_PointsTo hz hal (by omega))
              (ih halNext (by omega))
      _ ⊢ BlockInfo b bm ∗ PointsTo tags b o q el z ∗
            ArrayAt tags b (o + sizeofTy tags el) q el (List.replicate k z) :=
            (psep_left_comm _ _ _).mp

/-! ## 7. Composite Struct / Union Fields (`FieldVal`, `FieldAt`, `StructFields`) -/

/-- Recursive field-value descriptor supporting scalars, embedded arrays, nested structs,
raw byte slices (e.g. union views), and uninitialized padding. -/
inductive FieldVal where
  | scalar (ty : CTy) (v : Val)
  | array  (el : CTy) (vs : List Val)
  | nested (fields : List (String × Nat × FieldVal))
  | raw    (bs : List MemByte)
  | uninit (n : Nat)

mutual
/-- Spatial assertion for a single composite field at offset `o` inside block `b`. -/
def FieldAt (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) : FieldVal → PProp
  | .scalar ty v => PointsTo tags b o q ty v
  | .array el vs => ArrayAt tags b o q el vs
  | .nested flds => StructFields tags b o q flds
  | .raw bs => PointsToRaw b o q bs
  | .uninit n => UninitFrac b o q n

/-- Spatial assertion for a composite struct/union decomposed into per-field assertions
at base offset `o` inside block `b` (arbitrary offset, supporting nested structs and
embedded arrays!). -/
def StructFields (tags : TypeEnv) (b : BlockId) (o : Nat) (q : Frac) :
    List (String × Nat × FieldVal) → PProp
  | [] => pemp
  | (_, foff, fv) :: rest =>
    FieldAt tags b (o + foff) q fv ∗ StructFields tags b o q rest
end

@[simp] theorem StructFields_nil (tags : TypeEnv) (b o : Nat) (q : Frac) :
    StructFields tags b o q [] = pemp := rfl

@[simp] theorem StructFields_cons (tags : TypeEnv) (b o : Nat) (q : Frac)
    (nm : String) (foff : Nat) (fv : FieldVal) (rest : List (String × Nat × FieldVal)) :
    StructFields tags b o q ((nm, foff, fv) :: rest) =
      FieldAt tags b (o + foff) q fv ∗ StructFields tags b o q rest := rfl

mutual
/-- Exact fractional permission split/merge on `FieldAt`. -/
theorem FieldAt_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (tags : TypeEnv) (b o : Nat) : ∀ (fv : FieldVal),
    FieldAt tags b o (Frac.add q1 q2) fv ⊣⊢ FieldAt tags b o q1 fv ∗ FieldAt tags b o q2 fv
  | .scalar ty v => PointsTo_frac_add hc tags b o ty v
  | .array el vs => ArrayAt_frac_add hc tags b o el vs
  | .nested flds => StructFields_frac_add hc tags b o flds
  | .raw bs => PointsToRaw_frac_add hc b o bs
  | .uninit n => UninitFrac_frac_add hc b o n

/-- Exact fractional permission split/merge on `StructFields`. -/
theorem StructFields_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (tags : TypeEnv) (b o : Nat) : ∀ (fields : List (String × Nat × FieldVal)),
    StructFields tags b o (Frac.add q1 q2) fields ⊣⊢
      StructFields tags b o q1 fields ∗ StructFields tags b o q2 fields
  | [] => (psep_emp_left pemp).symm
  | (_, foff, fv) :: rest => by
    simp only [StructFields_cons]
    calc FieldAt tags b (o + foff) (Frac.add q1 q2) fv ∗ StructFields tags b o (Frac.add q1 q2) rest
        ⊣⊢ (FieldAt tags b (o + foff) q1 fv ∗ FieldAt tags b (o + foff) q2 fv) ∗
            (StructFields tags b o q1 rest ∗ StructFields tags b o q2 rest) :=
            psep_congr (FieldAt_frac_add hc tags b (o + foff) fv) (StructFields_frac_add hc tags b o rest)
      _ ⊣⊢ FieldAt tags b (o + foff) q1 fv ∗
            (FieldAt tags b (o + foff) q2 fv ∗
              (StructFields tags b o q1 rest ∗ StructFields tags b o q2 rest)) := psep_assoc _ _ _
      _ ⊣⊢ FieldAt tags b (o + foff) q1 fv ∗
            (StructFields tags b o q1 rest ∗
              (FieldAt tags b (o + foff) q2 fv ∗ StructFields tags b o q2 rest)) :=
            psep_congr (Equiv.refl _) (psep_left_comm _ _ _)
      _ ⊣⊢ (FieldAt tags b (o + foff) q1 fv ∗ StructFields tags b o q1 rest) ∗
            (FieldAt tags b (o + foff) q2 fv ∗ StructFields tags b o q2 rest) :=
            (psep_assoc _ _ _).symm
end

theorem StructFields_frac_split (tags : TypeEnv) (b o : Nat) (q : Frac)
    (fields : List (String × Nat × FieldVal)) :
    StructFields tags b o q fields ⊣⊢
      StructFields tags b o (Frac.split q).1 fields ∗
      StructFields tags b o (Frac.split q).2 fields := by
  have h := StructFields_frac_add (Frac.split_compat q) tags b o fields
  rwa [Frac.split_add q] at h

theorem StructFields_frac_half (tags : TypeEnv) (b o : Nat)
    (fields : List (String × Nat × FieldVal)) :
    StructFields tags b o Frac.full fields ⊣⊢
      StructFields tags b o Frac.half fields ∗
      StructFields tags b o Frac.half fields := by
  have h := StructFields_frac_add Frac.half_compat tags b o fields
  rwa [Frac.half_add_half] at h

/-- Look up a named field's `(offset, FieldVal)` in a composite field list. -/
def findField : List (String × Nat × FieldVal) → String → Option (Nat × FieldVal)
  | [], _ => none
  | (name, off, fv) :: rest, target =>
    if name = target then some (off, fv) else findField rest target

/-- Update the value of a named field in a composite field list (preserving its offset). -/
def updateField : List (String × Nat × FieldVal) → String → FieldVal →
    List (String × Nat × FieldVal)
  | [], _, _ => []
  | (name, off, fv) :: rest, target, fv' =>
    if name = target then (name, off, fv') :: rest else (name, off, fv) :: updateField rest target fv'

/-- Field focus / magic-wand borrow for `StructFields`:
focuses field `fname` as `FieldAt`, returning a `-∗` token that reassembles
`StructFields` with `updateField fields fname fv'` for any updated `fv'`. -/
theorem StructFields_focus_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {fields : List (String × Nat × FieldVal)} {fname : String} {foff : Nat} {fv : FieldVal}
    (hfind : findField fields fname = some (foff, fv)) :
    StructFields tags b o q fields ⊢
      FieldAt tags b (o + foff) q fv ∗
      pforall fun fv' =>
        FieldAt tags b (o + foff) q fv' -∗
        StructFields tags b o q (updateField fields fname fv') := by
  induction fields with
  | nil => cases hfind
  | cons entry rest ih =>
    obtain ⟨name, off, fv0⟩ := entry
    simp only [findField] at hfind
    by_cases hnm : name = fname
    · subst hnm
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨rfl, rfl⟩ := hfind
      simp only [StructFields_cons, updateField, ↓reduceIte]
      refine psep_mono_right (pforall_intro fun fv' => pwand_intro ?_)
      exact (psep_comm _ _).mp
    · simp only [hnm, ↓reduceIte] at hfind
      simp only [StructFields_cons, updateField, hnm, ↓reduceIte]
      have hsub := ih hfind
      refine (psep_mono_right hsub).trans ?_
      refine (psep_left_comm _ _ _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm _ _).mp.trans ?_
      refine pforall_intro fun fv' => pwand_intro ?_
      calc ((pforall fun w => FieldAt tags b (o + foff) q w -∗
              StructFields tags b o q (updateField rest fname w)) ∗
            FieldAt tags b (o + off) q fv0) ∗ FieldAt tags b (o + foff) q fv'
          ⊢ (FieldAt tags b (o + off) q fv0 ∗
              pforall fun w => FieldAt tags b (o + foff) q w -∗
                StructFields tags b o q (updateField rest fname w)) ∗
              FieldAt tags b (o + foff) q fv' :=
              psep_mono_left (psep_comm _ _).mp
        _ ⊢ FieldAt tags b (o + off) q fv0 ∗
              ((pforall fun w => FieldAt tags b (o + foff) q w -∗
                  StructFields tags b o q (updateField rest fname w)) ∗
                FieldAt tags b (o + foff) q fv') :=
              (psep_assoc _ _ _).mp
        _ ⊢ FieldAt tags b (o + off) q fv0 ∗
              ((FieldAt tags b (o + foff) q fv' -∗
                  StructFields tags b o q (updateField rest fname fv')) ∗
                FieldAt tags b (o + foff) q fv') :=
              psep_mono_right (psep_mono_left (pforall_elim fv'))
        _ ⊢ FieldAt tags b (o + off) q fv0 ∗
              StructFields tags b o q (updateField rest fname fv') :=
              psep_mono_right (pwand_mp _ _)

/-- Convenience scalar field borrow: focuses a scalar field directly as `PointsTo`. -/
theorem StructFields_focus_scalar_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {fields : List (String × Nat × FieldVal)} {fname : String} {foff : Nat}
    {ty : CTy} {v : Val}
    (hfind : findField fields fname = some (foff, .scalar ty v)) :
    StructFields tags b o q fields ⊢
      PointsTo tags b (o + foff) q ty v ∗
      pforall fun v' =>
        PointsTo tags b (o + foff) q ty v' -∗
        StructFields tags b o q (updateField fields fname (.scalar ty v')) := by
  refine (StructFields_focus_wand hfind).trans ?_
  exact psep_mono_right (pforall_intro fun v' => pforall_elim (FieldVal.scalar ty v'))

/-- Composed borrow focusing element `i` of an embedded array field inside a struct,
returning a single `-∗` that reassembles the entire enclosing struct! -/
theorem StructFields_focus_array_elem_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {fields : List (String × Nat × FieldVal)} {fname : String} {foff : Nat}
    {el : CTy} {vs : List Val} {i : Nat}
    (hfind : findField fields fname = some (foff, .array el vs))
    (hi : i < vs.length) :
    StructFields tags b o q fields ⊢
      PointsTo tags b (o + foff + i * sizeofTy tags el) q el vs[i] ∗
      pforall fun v' =>
        PointsTo tags b (o + foff + i * sizeofTy tags el) q el v' -∗
        StructFields tags b o q (updateField fields fname (.array el (vs.set i v'))) := by
  refine (StructFields_focus_wand hfind).trans ?_
  change ArrayAt tags b (o + foff) q el vs ∗ _ ⊢ _
  refine (psep_mono_left (ArrayAt_focus_wand hi)).trans ?_
  refine (psep_assoc _ _ _).mp.trans ?_
  refine psep_mono_right (pforall_intro fun v' => ?_)
  refine (psep_mono (pforall_elim v') (pforall_elim (.array el (vs.set i v')))).trans ?_
  exact pwand_trans _ _ _

/-- Composed borrow focusing a field inside a nested struct field, returning a single `-∗`
that reassembles the entire outer struct! -/
theorem StructFields_focus_nested_wand {tags : TypeEnv} {b o : Nat} {q : Frac}
    {outer inner : List (String × Nat × FieldVal)}
    {outerName innerName : String} {outerOff innerOff : Nat} {fv : FieldVal}
    (hOuter : findField outer outerName = some (outerOff, .nested inner))
    (hInner : findField inner innerName = some (innerOff, fv)) :
    StructFields tags b o q outer ⊢
      FieldAt tags b (o + outerOff + innerOff) q fv ∗
      pforall fun fv' =>
        FieldAt tags b (o + outerOff + innerOff) q fv' -∗
        StructFields tags b o q (updateField outer outerName (.nested (updateField inner innerName fv'))) := by
  refine (StructFields_focus_wand hOuter).trans ?_
  change StructFields tags b (o + outerOff) q inner ∗ _ ⊢ _
  refine (psep_mono_left (StructFields_focus_wand hInner)).trans ?_
  refine (psep_assoc _ _ _).mp.trans ?_
  refine psep_mono_right (pforall_intro fun fv' => ?_)
  refine (psep_mono (pforall_elim fv')
    (pforall_elim (.nested (updateField inner innerName fv')))).trans ?_
  exact pwand_trans _ _ _

/-- `memset(0)` over a contiguous byte range initializes a packed sequence of scalar
fields (and zero-filled padding) into a zero-initialized `StructFields`. -/
def zeroStructFields (tags : TypeEnv) (o : Nat) :
    List (String × CTy) → Option (List (String × Nat × FieldVal) × Nat)
  | [] => some ([], 0)
  | (nm, ty) :: rest =>
    match zeroVal? ty with
    | some z =>
      let sz := sizeofTy tags ty
      match zeroStructFields tags (o + sz) rest with
      | some (flds, restSz) => some ((nm, o, .scalar ty z) :: flds, sz + restSz)
      | none => none
    | none => none

/-- Helper: `memset(0)` converts zero bytes into a packed zero-initialized `StructFields`
(any explicit padding bytes can be modeled as `u8` fields or split with `PointsToRaw_append`). -/
theorem PointsToRaw_zero_to_StructFields {tags : TypeEnv} {b base : Nat} {bm : BlockMeta} {q : Frac}
    (specs : List (String × CTy)) (o : Nat)
    {flds : List (String × Nat × FieldVal)} {totalSz : Nat}
    (hzero : zeroStructFields tags o specs = some (flds, totalSz))
    (hhalExact : ∀ (nm : String) (off : Nat) (ty : CTy) (v : Val),
      (nm, off, .scalar ty v) ∈ flds → (bm.baseAddr.toNat + (base + off)) % alignofTy tags ty = 0)
    (hbound : base + o + totalSz ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b (base + o) q (List.replicate totalSz (.byte 0)) ⊢
      BlockInfo b bm ∗ StructFields tags b base q flds := by
  induction specs generalizing o flds totalSz with
  | nil =>
    simp only [zeroStructFields, Option.some.injEq, Prod.mk.injEq] at hzero
    obtain ⟨rfl, rfl⟩ := hzero
    simp only [List.replicate_zero, StructFields_nil]
    exact psep_mono_right (PointsToRaw_nil b (base + o) q).mp
  | cons spec rest ih =>
    obtain ⟨nm, ty⟩ := spec
    simp only [zeroStructFields] at hzero
    cases hz : zeroVal? ty with
    | none => rw [hz] at hzero; cases hzero
    | some z =>
      rw [hz] at hzero
      cases hrest : zeroStructFields tags (o + sizeofTy tags ty) rest with
      | none => rw [hrest] at hzero; cases hzero
      | some res =>
        obtain ⟨rflds, rsz⟩ := res
        rw [hrest] at hzero
        simp only [Option.some.injEq, Prod.mk.injEq] at hzero
        obtain ⟨rfl, rfl⟩ := hzero
        have halHead : (bm.baseAddr.toNat + (base + o)) % alignofTy tags ty = 0 :=
          hhalExact nm o ty z (.head _)
        have halTail : ∀ nm' off' ty' v', (nm', off', .scalar ty' v') ∈ rflds →
            (bm.baseAddr.toNat + (base + off')) % alignofTy tags ty' = 0 :=
          fun nm' off' ty' v' hmem => hhalExact nm' off' ty' v' (.tail _ hmem)
        rw [replicate_add]
        have hstepOff : base + o + sizeofTy tags ty = base + (o + sizeofTy tags ty) := by omega
        calc BlockInfo b bm ∗ PointsToRaw b (base + o) q
              (List.replicate (sizeofTy tags ty) (.byte 0) ++ List.replicate rsz (.byte 0))
            ⊢ BlockInfo b bm ∗
                (PointsToRaw b (base + o) q (List.replicate (sizeofTy tags ty) (.byte 0)) ∗
                 PointsToRaw b (base + (o + sizeofTy tags ty)) q (List.replicate rsz (.byte 0))) := by
                have h := PointsToRaw_append b (base + o) q
                  (List.replicate (sizeofTy tags ty) (.byte 0)) (List.replicate rsz (.byte 0))
                rw [List.length_replicate, hstepOff] at h
                exact psep_mono_right h.mp
          _ ⊢ (BlockInfo b bm ∗ BlockInfo b bm) ∗
                (PointsToRaw b (base + o) q (List.replicate (sizeofTy tags ty) (.byte 0)) ∗
                 PointsToRaw b (base + (o + sizeofTy tags ty)) q (List.replicate rsz (.byte 0))) :=
                psep_mono_left (duplicable_dup (BlockInfo b bm))
          _ ⊢ (BlockInfo b bm ∗ PointsToRaw b (base + o) q (List.replicate (sizeofTy tags ty) (.byte 0))) ∗
                (BlockInfo b bm ∗ PointsToRaw b (base + (o + sizeofTy tags ty)) q (List.replicate rsz (.byte 0))) := by
                calc (BlockInfo b bm ∗ BlockInfo b bm) ∗ _
                    ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ _) := (psep_assoc _ _ _).mp
                  _ ⊢ BlockInfo b bm ∗ (PointsToRaw b (base + o) q _ ∗
                        (BlockInfo b bm ∗ PointsToRaw b (base + (o + sizeofTy tags ty)) q _)) :=
                      psep_mono_right (psep_left_comm _ _ _).mp
                  _ ⊢ _ := (psep_assoc _ _ _).mpr
          _ ⊢ PointsTo tags b (base + o) q ty z ∗ (BlockInfo b bm ∗ StructFields tags b base q rflds) :=
                psep_mono
                  (PointsToRaw_zero_to_PointsTo hz halHead (by omega))
                  (ih (o + sizeofTy tags ty) hrest halTail (by omega))
          _ ⊢ BlockInfo b bm ∗ PointsTo tags b (base + o) q ty z ∗ StructFields tags b base q rflds :=
                (psep_left_comm _ _ _).mp

end SepLogic.PCM
