import SepLogic.PCM.WP
import SepLogic.CStr

/-!
# Wide Precondition Templates (`SepLogic.PCM.ApiTemplate`)

Hostile-input-by-default, composable public API precondition templates built over the
byte-granular fractional PCM (`SepLogic.PCM`), adding zero lines to the TCB:

- **Arbitrary pointer offsets & embedded structs**: every buffer, C-string, out-cell,
  and handle template is keyed by `(BlockId, Int64)` rather than whole-block offset `0`.
- **Same-allocation disjoint slices**: two non-overlapping `ReadBuf` / `WriteBuf` /
  `InOutBuf` / `OutCell` / `EmbeddedHandle` slices inside the **same** `BlockId`
  compose validly via `∗` (impossible under whole-block `PtrDisjoint`).
- **Zero-length `NULL` tolerance (ISO C2y WG14 N3322)**: `ReadBuf`, `WriteBuf`, and
  `InOutBuf` accept `.null` (or any pointer value) whenever `n = 0`.
- **Fractional read-only sharing**: `ReadBuf` and `CStrSlice` split and merge cleanly
  along fractional permissions `q : Frac`, allowing aliased read-only arguments.
- **Zero scalar domain restrictions**: `PureScalar` accepts every well-typed bit-pattern.
- **Concrete bridges**: direct soundness theorems connecting `PCMSt` over these templates
  to `C99.Spec.Readable`, `C99.Spec.Writable`, `C99.Spec.OptReadable`,
  `C99.Spec.OptWritable`, `C99.Spec.CString`, `C99.Spec.OptCString`,
  `C99.Spec.TypedCell`, `C99.Spec.OptTypedCell`, `Mem.readBytes`, `Mem.writeBytes`,
  and `Mem.strlenAt`.
-/

namespace SepLogic.PCM.ApiTemplate

open Machine C99 C99.Sem C99.Proof C99.Spec C99.Logic SepLogic.PCM

/-! ## Internal Helper Lemmas -/

private theorem int64_ofInt_toInt_self (x : Int64) : Int64.ofInt x.toInt = x := by
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2
  exact BitVec.ofInt_toInt

private theorem int64_ofInt_toNat_eq {off : Int64} (h0 : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt.toNat : Int) = off := by
  have hcast : (off.toInt.toNat : Int) = off.toInt := Int.toNat_of_nonneg h0
  rw [hcast]
  exact int64_ofInt_toInt_self off

private theorem bytesSlice_get_local {b o i : Nat} {q : Frac} {bs : List MemByte}
    (hlo : o ≤ i) (hhi : i < o + bs.length) :
    (Heaplet.bytesSlice b o q bs).bytes (b, i) = some (q, bs[i - o]'(by omega)) := by
  unfold Heaplet.bytesSlice
  dsimp only
  split
  · rfl
  · next h => exact absurd ⟨rfl, hlo, hhi⟩ h

private theorem bytesSlice_disjoint_compat {b o1 o2 : Nat} {q1 q2 : Frac}
    {bs1 bs2 : List MemByte}
    (hdisj : o1 + bs1.length ≤ o2 ∨ o2 + bs2.length ≤ o1) :
    Heaplet.Compat (Heaplet.bytesSlice b o1 q1 bs1) (Heaplet.bytesSlice b o2 q2 bs2) := by
  refine ⟨?_, fun _ _ _ h => (by cases h), fun _ => .inl rfl⟩
  intro ⟨x, i⟩ qa va qb vb e1 e2
  simp only [Heaplet.bytesSlice] at e1 e2
  split at e1
  · next h1 =>
    split at e2
    · next h2 => omega
    · cases e2
  · cases e1

private theorem compat_metaOnly_bytesSlice (b : BlockId) (bm : BlockMeta)
    (b' o : Nat) (q : Frac) (bs : List MemByte) :
    Heaplet.Compat (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b' o q bs) :=
  ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ => .inl rfl⟩

/-! ## 1. Pure Scalar Values (`PureScalar`) -/

/-- Hostile-input scalar precondition: `v` has C ABI type `ty` with **zero** range
restrictions (accepts every bit-pattern of `ty`). Lives on `pemp` and is `Duplicable`. -/
def PureScalar (ty : CTy) (v : Val) : PProp :=
  ⌜C99.Spec.ValHasCTy ty v⌝

instance (ty : CTy) (v : Val) : Duplicable (PureScalar ty v) :=
  inferInstanceAs (Duplicable ⌜C99.Spec.ValHasCTy ty v⌝)

theorem PureScalar_int (k : IntKind) (bv : BitVec k.bits) :
    pemp ⊢ PureScalar (.int k) (.int k bv) :=
  ppure_intro ⟨bv, rfl⟩

theorem PureScalar_ptr_null (ty : CTy) :
    pemp ⊢ PureScalar (.ptr ty) .null :=
  ppure_intro (Or.inl rfl)

theorem PureScalar_ptr (ty : CTy) (b : BlockId) (off : Int64) (origin : Option PtrOrigin := none) :
    pemp ⊢ PureScalar (.ptr ty) (.ptr b off origin) :=
  ppure_intro (Or.inr ⟨b, off, origin, rfl⟩)

theorem PureScalar_void :
    pemp ⊢ PureScalar .void .void :=
  ppure_intro rfl

/-! ## 2. Concrete Initialized Bytes Predicate (`ConcreteBytes`) -/

/-- Every `MemByte` in `bs` is a concrete initialized `UInt8` byte (no `.undef` or
pointer fragments). -/
def ConcreteBytes (bs : List MemByte) : Prop :=
  ∀ mb ∈ bs, ∃ u : UInt8, mb = .byte u

theorem ConcreteBytes_nil : ConcreteBytes [] :=
  fun _ h => by cases h

theorem ConcreteBytes_map_byte (us : List UInt8) : ConcreteBytes (us.map MemByte.byte) := by
  intro mb hmem
  rcases List.mem_map.mp hmem with ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

theorem ConcreteBytes_append {bs1 bs2 : List MemByte}
    (h1 : ConcreteBytes bs1) (h2 : ConcreteBytes bs2) : ConcreteBytes (bs1 ++ bs2) := by
  intro mb hmem
  rcases List.mem_append.mp hmem with hm | hm
  · exact h1 mb hm
  · exact h2 mb hm

/-! ## 3. Fractional Read-Only Buffer Slice (`ReadBuf`) -/

/-- Wide read-only buffer slice `[p, p + n)` holding bytes `bs` with fractional
permission `q : Frac`.
- When `n = 0`, `p` may be `.null` or any pointer value (owns `pemp`, requires `bs = []`).
- When `n > 0`, `p = .ptr b off` at **arbitrary** non-negative offset `off`, with
  `bs.length = n` and fractional byte ownership `PointsToRaw b off.toInt.toNat q bs`. -/
def ReadBuf (p : Val) (n : Nat) (q : Frac) (bs : List MemByte) : PProp :=
  fun h =>
    (n = 0 ∧ bs = [] ∧ pemp h) ∨
    (0 < n ∧ ∃ (b : BlockId) (off : Int64) (origin : Option PtrOrigin),
      p = .ptr b off origin ∧ PtrOrigin.covers origin off.toInt n ∧ 0 ≤ off.toInt ∧ bs.length = n ∧
      PointsToRaw b off.toInt.toNat q bs h)

theorem ReadBuf_zero (p : Val) (q : Frac) : ReadBuf p 0 q [] ⊣⊢ pemp := by
  intro h
  constructor
  · rintro (⟨_, _, hemp⟩ | ⟨hpos, _⟩)
    · exact hemp
    · omega
  · intro hemp
    exact Or.inl ⟨rfl, rfl, hemp⟩

theorem ReadBuf_zero_null (q : Frac) : pemp ⊢ ReadBuf .null 0 q [] :=
  (ReadBuf_zero .null q).mpr

theorem ReadBuf_of_ptr_origin {b : BlockId} {off : Int64} {q : Frac} {bs : List MemByte}
    (h0 : 0 ≤ off.toInt)
    {origin : Option PtrOrigin} (hcover : PtrOrigin.covers origin off.toInt bs.length = true) :
    PointsToRaw b off.toInt.toNat q bs ⊢ ReadBuf (.ptr b off origin) bs.length q bs := by
  intro h hraw
  cases bs with
  | nil =>
    have hemp : pemp h := (PointsToRaw_nil b off.toInt.toNat q).mp h hraw
    exact Or.inl ⟨rfl, rfl, hemp⟩
  | cons x xs =>
    exact Or.inr ⟨Nat.succ_pos _, b, off, origin, rfl, hcover, h0, rfl, hraw⟩

theorem ReadBuf_of_ptr {b : BlockId} {off : Int64} {q : Frac} {bs : List MemByte}
    (h0 : 0 ≤ off.toInt) :
    PointsToRaw b off.toInt.toNat q bs ⊢ ReadBuf (.ptr b off) bs.length q bs :=
  ReadBuf_of_ptr_origin h0 (origin := none) rfl

/-- Exact fractional permission splitting and merging on `ReadBuf`. -/
theorem ReadBuf_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (p : Val) (n : Nat) (bs : List MemByte) :
    ReadBuf p n (Frac.add q1 q2) bs ⊣⊢ ReadBuf p n q1 bs ∗ ReadBuf p n q2 bs := by
  intro h
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hpos, b, off, origin, rfl, hcover, h0, hlen, hraw⟩)
    · refine ⟨Heaplet.empty, Heaplet.empty, Heaplet.compat_empty_left _, rfl,
        Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨h1, h2, hcm, hop, hraw1, hraw2⟩ :=
        (PointsToRaw_frac_add hc b off.toInt.toNat bs).mp h hraw
      exact ⟨h1, h2, hcm, hop,
        Or.inr ⟨hpos, b, off, origin, rfl, hcover, h0, hlen, hraw1⟩,
        Or.inr ⟨hpos, b, off, origin, rfl, hcover, h0, hlen, hraw2⟩⟩
  · rintro ⟨h1, h2, hcm, rfl, hr1, hr2⟩
    rcases hr1 with ⟨rfl, rfl, rfl⟩ | ⟨hpos, b1, off1, origin1, hp1, hcover1, h01, hlen1, hraw1⟩
    · rcases hr2 with ⟨_, _, rfl⟩ | ⟨hpos, _⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · omega
    · rcases hr2 with ⟨hn0, _⟩ | ⟨_, b2, off2, origin2, hp2, _, _, _, hraw2⟩
      · omega
      · rw [hp1] at hp2
        injection hp2 with hb hoff
        subst hb; subst hoff
        have hraw := (PointsToRaw_frac_add hc b1 off1.toInt.toNat bs).mpr
          (Heaplet.op h1 h2) ⟨h1, h2, hcm, rfl, hraw1, hraw2⟩
        exact Or.inr ⟨hpos, b1, off1, origin1, hp1, hcover1, h01, hlen1, hraw⟩

/-- Split one `ReadBuf` into two equal read-only halves (`q ↦ q/2 ∗ q/2`) for aliased
or concurrent readers. -/
theorem ReadBuf_split_frac (p : Val) (n : Nat) (q : Frac) (bs : List MemByte) :
    ReadBuf p n q bs ⊣⊢
      ReadBuf p n (Frac.split q).1 bs ∗ ReadBuf p n (Frac.split q).2 bs := by
  have h := ReadBuf_frac_add (Frac.split_compat q) p n bs
  rwa [Frac.split_add q] at h

/-- Concrete `Mem.readBytes` directly from `PCMSt m (ReadBuf p n q bs ∗ R) F` (when `0 < n`). -/
theorem ReadBuf_readBytes {m : Mem} {p : Val} {n : Nat} {q : Frac}
    {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (ReadBuf p n q bs ∗ R) F)
    (hn : 0 < n) :
    ∃ b off origin, p = .ptr b off origin ∧ m.readBytes b off n = some bs := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hrb, hr⟩, hH⟩ := hs
  rcases hrb with ⟨hn0, _⟩ | ⟨_, b, off, origin, hp, hcover, h0, hlen, hraw⟩
  · omega
  · have hpos : 0 < bs.length := by omega
    have hread := PCMSt.readBytes (m := m) (b := b) (o := off.toInt.toNat) (q := q)
      (bs := bs) (R := R) (F := F) ⟨Heaplet.op h1 h2, ⟨h1, h2, hc12, rfl, hraw, hr⟩, hH⟩ hpos
    rw [int64_ofInt_toNat_eq h0, hlen] at hread
    exact ⟨b, off, origin, hp, hread⟩

/-- Bridge from `PCMSt m (ReadBuf p n q bs ∗ R) F` to `C99.Spec.Readable m p n`. -/
theorem ReadBuf_to_Readable {m : Mem} {p : Val} {n : Nat} {q : Frac}
    {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (ReadBuf p n q bs ∗ R) F)
    (hn : 0 < n)
    (hbytes : ConcreteBytes bs) :
    C99.Spec.Readable m p n := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hrb, _⟩, hH⟩ := hs
  rcases hrb with ⟨hn0, _⟩ | ⟨_, b, off, origin, hp, hcover, h0, hlen, rfl⟩
  · omega
  · have hH1 := hH.drop_right hc12
    have e0 : (Heaplet.bytesSlice b off.toInt.toNat q bs).bytes (b, off.toInt.toNat) =
        some (q, bs[0]'(by omega)) := by
      rw [bytesSlice_get_local (Nat.le_refl _) (by omega)]
      simp
    obtain ⟨blk, hlive, _, _⟩ := hH1.byte e0
    have eLast : (Heaplet.bytesSlice b off.toInt.toNat q bs).bytes
        (b, off.toInt.toNat + (n - 1)) = some (q, bs[n - 1]'(by omega)) := by
      rw [bytesSlice_get_local (by omega) (by omega)]
      congr 1; congr 1; simp [Nat.add_sub_cancel_left]
    obtain ⟨blk', hlive', hltLast, _⟩ := hH1.byte eLast
    rw [hlive, Option.some.injEq] at hlive'
    subst hlive'
    have hin : Mem.inBounds blk off n = true := inBounds_iff.mpr ⟨h0, by omega⟩
    refine ⟨b, off, blk, origin, hp, hlive, hin, hcover, fun i hi => ?_⟩
    have ei : (Heaplet.bytesSlice b off.toInt.toNat q bs).bytes (b, off.toInt.toNat + i) =
        some (q, bs[i]'(by omega)) := by
      rw [bytesSlice_get_local (by omega) (by omega)]
      congr 1; congr 1; simp [Nat.add_sub_cancel_left]
    obtain ⟨blkI, hliveI, _, hvI⟩ := hH1.byte ei
    rw [hlive, Option.some.injEq] at hliveI
    subst hliveI
    obtain ⟨u, hu⟩ := hbytes (bs[i]'(by omega)) (List.getElem_mem _)
    exact ⟨u, hvI.trans hu⟩

/-- Bridge from `ReadBuf` to `C99.Spec.OptReadable` (handling both `n = 0 ∧ p = .null` and `n > 0`). -/
theorem ReadBuf_to_OptReadable {m : Mem} {p : Val} {n : Nat} {q : Frac}
    {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (ReadBuf p n q bs ∗ R) F)
    (hnull : n = 0 → p = .null)
    (hbytes : ConcreteBytes bs) :
    C99.Spec.OptReadable m p n := by
  by_cases hn : n = 0
  · exact Or.inl ⟨hnull hn, hn⟩
  · exact Or.inr (ReadBuf_to_Readable hs (Nat.pos_of_ne_zero hn) hbytes)

/-! ## 4. Exclusive Writable Buffer Slice (`WriteBuf`) & Read-Write Buffer (`InOutBuf`) -/

/-- Wide exclusive writable buffer slice `[p, p + n)` of uninitialized/arbitrary bytes.
- When `n = 0`, `p` may be `.null` or any pointer value (owns `pemp`).
- When `n > 0`, `p = .ptr b off` at **arbitrary** non-negative offset `off`, bundling
  duplicable `BlockInfo b bm` (`bm.perm = .rw`) with exclusive `Uninit b off.toInt.toNat n`.
  Because `BlockInfo` is duplicable and `Uninit` is byte-granular, two disjoint `WriteBuf`s
  or a `ReadBuf ∗ WriteBuf` inside the **same** `BlockId` compose validly via `∗`! -/
def WriteBuf (p : Val) (n : Nat) : PProp :=
  fun h =>
    (n = 0 ∧ pemp h) ∨
    (0 < n ∧ ∃ (b : BlockId) (off : Int64) (bm : BlockMeta) (origin : Option PtrOrigin),
      p = .ptr b off origin ∧ PtrOrigin.covers origin off.toInt n ∧ 0 ≤ off.toInt ∧ bm.perm = .rw ∧
      (BlockInfo b bm ∗ Uninit b off.toInt.toNat n) h)

/-- Wide exclusive read-write buffer slice `[p, p + n)` carrying initial contents `bs`.
- When `n = 0`, `p` may be `.null` or any pointer value (owns `pemp`, requires `bs = []`).
- When `n > 0`, `p = .ptr b off` at arbitrary `off` with `bm.perm = .rw` and full ownership
  `BlockInfo b bm ∗ PointsToRaw b off.toInt.toNat Frac.full bs`. -/
def InOutBuf (p : Val) (n : Nat) (bs : List MemByte) : PProp :=
  fun h =>
    (n = 0 ∧ bs = [] ∧ pemp h) ∨
    (0 < n ∧ ∃ (b : BlockId) (off : Int64) (bm : BlockMeta) (origin : Option PtrOrigin),
      p = .ptr b off origin ∧ PtrOrigin.covers origin off.toInt n ∧ 0 ≤ off.toInt ∧ bm.perm = .rw ∧ bs.length = n ∧
      (BlockInfo b bm ∗ PointsToRaw b off.toInt.toNat Frac.full bs) h)

theorem WriteBuf_zero (p : Val) : WriteBuf p 0 ⊣⊢ pemp := by
  intro h
  constructor
  · rintro (⟨_, hemp⟩ | ⟨hpos, _⟩)
    · exact hemp
    · omega
  · intro hemp
    exact Or.inl ⟨rfl, hemp⟩

theorem WriteBuf_zero_null : pemp ⊢ WriteBuf .null 0 :=
  (WriteBuf_zero .null).mpr

theorem InOutBuf_zero (p : Val) : InOutBuf p 0 [] ⊣⊢ pemp := by
  intro h
  constructor
  · rintro (⟨_, _, hemp⟩ | ⟨hpos, _⟩)
    · exact hemp
    · omega
  · intro hemp
    exact Or.inl ⟨rfl, rfl, hemp⟩

theorem InOutBuf_zero_null : pemp ⊢ InOutBuf .null 0 [] :=
  (InOutBuf_zero .null).mpr

theorem WriteBuf_of_ptr_origin {b : BlockId} {off : Int64} {bm : BlockMeta} {n : Nat}
    (hn : 0 < n) (h0 : 0 ≤ off.toInt) (hrw : bm.perm = .rw)
    {origin : Option PtrOrigin} (hcover : PtrOrigin.covers origin off.toInt n = true) :
    BlockInfo b bm ∗ Uninit b off.toInt.toNat n ⊢ WriteBuf (.ptr b off origin) n :=
  fun _ h => Or.inr ⟨hn, b, off, bm, origin, rfl, hcover, h0, hrw, h⟩

theorem WriteBuf_of_ptr {b : BlockId} {off : Int64} {bm : BlockMeta} {n : Nat}
    (hn : 0 < n) (h0 : 0 ≤ off.toInt) (hrw : bm.perm = .rw) :
    BlockInfo b bm ∗ Uninit b off.toInt.toNat n ⊢ WriteBuf (.ptr b off) n :=
  WriteBuf_of_ptr_origin hn h0 hrw (origin := none) rfl

theorem InOutBuf_of_ptr_origin {b : BlockId} {off : Int64} {bm : BlockMeta} {bs : List MemByte}
    (hn : 0 < bs.length) (h0 : 0 ≤ off.toInt) (hrw : bm.perm = .rw)
    {origin : Option PtrOrigin} (hcover : PtrOrigin.covers origin off.toInt bs.length = true) :
    BlockInfo b bm ∗ PointsToRaw b off.toInt.toNat Frac.full bs ⊢
      InOutBuf (.ptr b off origin) bs.length bs :=
  fun _ h => Or.inr ⟨hn, b, off, bm, origin, rfl, hcover, h0, hrw, rfl, h⟩

theorem InOutBuf_of_ptr {b : BlockId} {off : Int64} {bm : BlockMeta} {bs : List MemByte}
    (hn : 0 < bs.length) (h0 : 0 ≤ off.toInt) (hrw : bm.perm = .rw) :
    BlockInfo b bm ∗ PointsToRaw b off.toInt.toNat Frac.full bs ⊢
      InOutBuf (.ptr b off) bs.length bs :=
  InOutBuf_of_ptr_origin hn h0 hrw (origin := none) rfl

/-- Forget initial byte contents to downgrade `InOutBuf` into `WriteBuf`. -/
theorem InOutBuf_to_WriteBuf (p : Val) (n : Nat) (bs : List MemByte) :
    InOutBuf p n bs ⊢ WriteBuf p n := by
  rintro h (⟨rfl, _, hemp⟩ | ⟨hpos, b, off, bm, origin, hp, hcover, h0, hrw, hlen, hmb⟩)
  · exact Or.inl ⟨rfl, hemp⟩
  · refine Or.inr ⟨hpos, b, off, bm, origin, hp, hcover, h0, hrw, ?_⟩
    exact psep_mono_right (by rw [← hlen]; exact PointsToRaw_to_Uninit b off.toInt.toNat bs) h hmb

/-- Bridge from `PCMSt m (WriteBuf p n ∗ R) F` to `C99.Spec.Writable m p n`. -/
theorem WriteBuf_to_Writable {m : Mem} {p : Val} {n : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (WriteBuf p n ∗ R) F)
    (hn : 0 < n) :
    C99.Spec.Writable m p n := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hwb, _⟩, hH⟩ := hs
  rcases hwb with ⟨hn0, _⟩ | ⟨_, b, off, bm, origin, hp, hcover, h0, hrw, hmb⟩
  · omega
  · obtain ⟨hM, hU, hcMU, rfl, rfl, bs, hP, hB, _, rfl, ⟨hbsLen, rfl⟩, rfl⟩ := hmb
    rw [Heaplet.op_empty_left] at hcMU hc12 hH
    have hH1 := hH.drop_right hc12
    have hHB := hH1.drop_left hcMU
    have hHM := hH1.drop_right hcMU
    have e0 : (Heaplet.bytesSlice b off.toInt.toNat Frac.full bs).bytes (b, off.toInt.toNat) =
        some (Frac.full, bs[0]'(by omega)) := by
      rw [bytesSlice_get_local (Nat.le_refl _) (by omega)]
      simp
    obtain ⟨blk, hlive, _, _⟩ := hHB.byte e0
    have eLast : (Heaplet.bytesSlice b off.toInt.toNat Frac.full bs).bytes
        (b, off.toInt.toNat + (n - 1)) = some (Frac.full, bs[n - 1]'(by omega)) := by
      rw [bytesSlice_get_local (by omega) (by omega)]
      congr 1; congr 1; simp [Nat.add_sub_cancel_left]
    obtain ⟨blk', hlive', hltLast, _⟩ := hHB.byte eLast
    rw [hlive, Option.some.injEq] at hlive'
    subst hlive'
    have hbm : BlockMeta.ofBlock blk = bm := hHM.meta_eq (by simp [Heaplet.metaOnly]) hlive
    have hperm : blk.perm = .rw := by
      have := congrArg BlockMeta.perm hbm
      simpa [BlockMeta.ofBlock, hrw] using this
    exact ⟨b, off, blk, origin, hp, hlive, hperm, inBounds_iff.mpr ⟨h0, by omega⟩, hcover⟩

/-- Bridge from `WriteBuf` to `C99.Spec.OptWritable`. -/
theorem WriteBuf_to_OptWritable {m : Mem} {p : Val} {n : Nat} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (WriteBuf p n ∗ R) F)
    (hnull : n = 0 → p = .null) :
    C99.Spec.OptWritable m p n := by
  by_cases hn : n = 0
  · exact Or.inl ⟨hnull hn, hn⟩
  · exact Or.inr (WriteBuf_to_Writable hs (Nat.pos_of_ne_zero hn))

/-- Bridge from `InOutBuf` to `C99.Spec.Writable`. -/
theorem InOutBuf_to_Writable {m : Mem} {p : Val} {n : Nat} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (InOutBuf p n bs ∗ R) F)
    (hn : 0 < n) :
    C99.Spec.Writable m p n :=
  WriteBuf_to_Writable (hs.conseq (psep_mono_left (InOutBuf_to_WriteBuf p n bs))) hn

/-- Bridge from `InOutBuf` to `C99.Spec.Readable` (for concrete bytes). -/
theorem InOutBuf_to_Readable {m : Mem} {p : Val} {n : Nat} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (InOutBuf p n bs ∗ R) F)
    (hn : 0 < n)
    (hbytes : ConcreteBytes bs) :
    C99.Spec.Readable m p n := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hio, hR⟩, hH⟩ := hs
  rcases hio with ⟨hn0, _⟩ | ⟨hpos, b, off, bm, origin, hp, hcover, h0, _, hlen, hM, hB, hcMB, rfl, rfl, hraw⟩
  · omega
  · have ⟨hcB2, hcM_B2⟩ := Heaplet.compat_op_left hcMB hc12
    have hReadSt : PCMSt m (ReadBuf p n Frac.full bs ∗ (BlockInfo b bm ∗ R)) F := by
      refine ⟨Heaplet.op hB (Heaplet.op (Heaplet.metaOnly b bm) h2), ?_, ?_⟩
      · have hcomm1 : Heaplet.Compat hB (Heaplet.op (Heaplet.metaOnly b bm) h2) := by
          have hc12' : Heaplet.Compat (Heaplet.op hB (Heaplet.metaOnly b bm)) h2 := by
            rw [Heaplet.op_comm hcMB.symm]; exact hc12
          exact (Heaplet.compat_op_left hcMB.symm hc12').2
        have hcM2 : Heaplet.Compat (Heaplet.metaOnly b bm) h2 := by
          have hc12' : Heaplet.Compat (Heaplet.op hB (Heaplet.metaOnly b bm)) h2 := by
            rw [Heaplet.op_comm hcMB.symm]; exact hc12
          exact (Heaplet.compat_op_left hcMB.symm hc12').1
        exact ⟨hB, Heaplet.op (Heaplet.metaOnly b bm) h2, hcomm1, rfl,
          Or.inr ⟨hpos, b, off, origin, hp, hcover, h0, hlen, hraw⟩,
          ⟨Heaplet.metaOnly b bm, h2, hcM2, rfl, rfl, hR⟩⟩
      · have heq : Heaplet.op (Heaplet.op (Heaplet.metaOnly b bm) hB) h2 =
            Heaplet.op hB (Heaplet.op (Heaplet.metaOnly b bm) h2) := by
          rw [Heaplet.op_comm hcMB, Heaplet.op_assoc]
        rwa [← heq]
    exact ReadBuf_to_Readable hReadSt hn hbytes

/-- Concrete `Mem.writeBytes` directly into a `WriteBuf`, upgrading it to `InOutBuf`
while automatically framing `R` untouched (including sibling slices of the SAME block!). -/
theorem WriteBuf_writeBytes {m : Mem} {p : Val} {n : Nat} {bs' : List MemByte}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (WriteBuf p n ∗ R) F)
    (hn : 0 < n)
    (hlen : bs'.length = n) :
    ∃ b off m' origin, p = .ptr b off origin ∧ m.writeBytes b off bs' = some m' ∧
      PCMSt m' (InOutBuf p n bs' ∗ R) F := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hwb, hr⟩, hH⟩ := hs
  rcases hwb with ⟨hn0, _⟩ | ⟨hpos, b, off, bm, origin, hp, hcover, h0, hrw, hmb⟩
  · omega
  · have hsRaw : PCMSt m (BlockInfo b bm ∗ Uninit b off.toInt.toNat n ∗ R) F := by
      obtain ⟨hM, hU, hcMU, rfl, hMi, hUi⟩ := hmb
      have ⟨hcU2, hcM_U2⟩ := Heaplet.compat_op_left hcMU hc12
      refine ⟨Heaplet.op hM (Heaplet.op hU h2),
        ⟨hM, Heaplet.op hU h2, hcM_U2, rfl, hMi, ⟨hU, h2, hcU2, rfl, hUi, hr⟩⟩, ?_⟩
      rwa [← Heaplet.op_assoc]
    obtain ⟨m', hwrite, hs'⟩ := PCMSt.writeBytes_uninit hsRaw hrw hlen (by omega)
    rw [int64_ofInt_toNat_eq h0] at hwrite
    refine ⟨b, off, m', origin, hp, hwrite, hs'.conseq ?_⟩
    refine (psep_assoc _ _ _).mpr.trans (psep_mono_left ?_)
    intro h hm
    exact Or.inr ⟨hpos, b, off, bm, origin, hp, hcover, h0, hrw, hlen, hm⟩

/-! ## 5. Same-Allocation Sub-Slice Composition (`ReadBuf ∗ WriteBuf` & `WriteBuf ∗ WriteBuf`) -/

/-- **Same-allocation sub-slice entailment**: a `ReadBuf` and a `WriteBuf` inside the
**same** `BlockId` compose directly via `∗` from disjoint byte slices of block `b`. -/
theorem ReadBuf_WriteBuf_same_alloc_entails
    {b : BlockId} {bm : BlockMeta} {off1 off2 : Int64} {q : Frac}
    {bs1 : List MemByte} {n2 : Nat}
    (hrw : bm.perm = .rw) (hn2 : 0 < n2)
    (h01 : 0 ≤ off1.toInt) (h02 : 0 ≤ off2.toInt) :
    BlockInfo b bm ∗ PointsToRaw b off1.toInt.toNat q bs1 ∗ Uninit b off2.toInt.toNat n2 ⊢
      ReadBuf (.ptr b off1) bs1.length q bs1 ∗ WriteBuf (.ptr b off2) n2 := by
  calc BlockInfo b bm ∗ PointsToRaw b off1.toInt.toNat q bs1 ∗ Uninit b off2.toInt.toNat n2
      ⊢ PointsToRaw b off1.toInt.toNat q bs1 ∗ (BlockInfo b bm ∗ Uninit b off2.toInt.toNat n2) := by
          pcm_cancel
    _ ⊢ ReadBuf (.ptr b off1) bs1.length q bs1 ∗ WriteBuf (.ptr b off2) n2 :=
          psep_mono (ReadBuf_of_ptr h01) (WriteBuf_of_ptr hn2 h02 hrw)

/-- **Concrete single-block witness (`ReadBuf_WriteBuf_same_alloc`)**:
two arbitrary non-overlapping slices `[off1, off1 + n1)` and `[off2, off2 + n2)` inside
the **same** concrete allocation `m.blocks b = some blk` compose validly via `∗`! -/
theorem ReadBuf_WriteBuf_same_alloc
    {m : Mem} {b : BlockId} {blk : Block} {off1 off2 : Int64} {q : Frac}
    {n1 n2 : Nat}
    (hblk : m.blocks b = some blk)
    (hrw : blk.perm = .rw)
    (h1 : Mem.inBounds blk off1 n1 = true)
    (h2 : Mem.inBounds blk off2 n2 = true)
    (hdisj : off1.toInt.toNat + n1 ≤ off2.toInt.toNat ∨
             off2.toInt.toNat + n2 ≤ off1.toInt.toNat) :
    let bs1 := (List.range n1).map fun i => blk.bytes (off1.toInt.toNat + i)
    PCMSt m (ReadBuf (.ptr b off1) n1 q bs1 ∗ WriteBuf (.ptr b off2) n2) Heaplet.empty := by
  intro bs1
  obtain ⟨h01, hbd1⟩ := inBounds_iff.mp h1
  obtain ⟨h02, hbd2⟩ := inBounds_iff.mp h2
  let bm := BlockMeta.ofBlock blk
  let bs2 := (List.range n2).map fun i => blk.bytes (off2.toInt.toNat + i)
  have hlen1 : bs1.length = n1 := by simp [bs1]
  have hlen2 : bs2.length = n2 := by simp [bs2]
  have hvalid1 : Heaplet.ValidIn m (Heaplet.bytesSlice b off1.toInt.toNat q bs1) := by
    refine ⟨?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    intro x i q' v he
    simp only [Heaplet.bytesSlice] at he
    split at he
    · next hc =>
      obtain ⟨rfl, hlo, hhi⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      refine ⟨blk, hblk, by omega, ?_⟩
      simp only [bs1, List.getElem_map, List.getElem_range]
      congr 1; omega
    · cases he
  have hvalid2 : Heaplet.ValidIn m (Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2) := by
    refine ⟨?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    intro x i q' v he
    simp only [Heaplet.bytesSlice] at he
    split at he
    · next hc =>
      obtain ⟨rfl, hlo, hhi⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      refine ⟨blk, hblk, by omega, ?_⟩
      simp only [bs2, List.getElem_map, List.getElem_range]
      congr 1; omega
    · cases he
  have hvalidM : Heaplet.ValidIn m (Heaplet.metaOnly b bm) := by
    refine ⟨fun _ _ _ _ h => (by cases h), ?_, fun _ _ _ h => (by cases h)⟩
    intro x xm hx
    simp only [Heaplet.metaOnly] at hx
    by_cases hxb : x = b
    · subst hxb
      simp only [↓reduceIte, Option.some.injEq] at hx
      subst hx
      refine ⟨lt_nextBlock_of_some hblk, fun blk' hblk' => ?_⟩
      rw [hblk, Option.some.injEq] at hblk'; subst hblk'; rfl
    · simp [hxb] at hx
  have hcm12 : Heaplet.Compat (Heaplet.bytesSlice b off1.toInt.toNat q bs1)
      (Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2) :=
    bytesSlice_disjoint_compat (by rw [hlen1, hlen2]; exact hdisj)
  have hcmM2 := compat_metaOnly_bytesSlice b bm b off2.toInt.toNat Frac.full bs2
  have hcm1M : Heaplet.Compat (Heaplet.bytesSlice b off1.toInt.toNat q bs1) (Heaplet.metaOnly b bm) :=
    (compat_metaOnly_bytesSlice b bm b off1.toInt.toNat q bs1).symm
  have hcm1_M2 : Heaplet.Compat (Heaplet.bytesSlice b off1.toInt.toNat q bs1)
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2)) := by
    refine ⟨?_, fun _ _ _ h => (by cases h), fun _ => .inl rfl⟩
    intro p qa va qb vb e1 e2
    simp only [Heaplet.op, Heaplet.metaOnly] at e2
    exact hcm12.1 p qa va qb vb e1 e2
  by_cases hn2 : n2 = 0
  · subst hn2
    have hs1 : PCMSt m (ReadBuf (.ptr b off1) n1 q bs1) Heaplet.empty := by
      refine ⟨Heaplet.bytesSlice b off1.toInt.toNat q bs1, ?_,
        Heaplet.compat_empty_right _, by rw [Heaplet.op_empty_right]; exact hvalid1⟩
      simpa [hlen1] using ReadBuf_of_ptr (b := b) (off := off1) (q := q) (bs := bs1) h01 _ rfl
    refine hs1.conseq ?_
    exact (psep_emp_right _).mpr.trans (psep_mono_right (WriteBuf_zero _).mpr)
  · have hpos2 : 0 < n2 := Nat.pos_of_ne_zero hn2
    let h1E := Heaplet.bytesSlice b off1.toInt.toNat q bs1
    let h2E := Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2)
    have hvalid2All : Heaplet.ValidIn m h2E :=
      (Heaplet.ValidIn.op_iff hcmM2).mpr ⟨hvalidM, hvalid2⟩
    have hvalidAll : Heaplet.ValidIn m (Heaplet.op h1E h2E) :=
      (Heaplet.ValidIn.op_iff hcm1_M2).mpr ⟨hvalid1, hvalid2All⟩
    refine ⟨Heaplet.op h1E h2E, ⟨h1E, h2E, hcm1_M2, rfl, ?_, ?_⟩,
      Heaplet.compat_empty_right _, by rw [Heaplet.op_empty_right]; exact hvalidAll⟩
    · simpa [hlen1] using ReadBuf_of_ptr (b := b) (off := off1) (q := q) (bs := bs1) h01 h1E rfl
    · refine Or.inr ⟨hpos2, b, off2, bm, none, rfl, rfl, h02, hrw, ?_⟩
      exact ⟨Heaplet.metaOnly b bm, Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2, hcmM2,
        rfl, rfl, bs2, Heaplet.empty, Heaplet.bytesSlice b off2.toInt.toNat Frac.full bs2,
        Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen2, rfl⟩, rfl⟩

/-- Two non-overlapping `WriteBuf`s inside the **same** `BlockId` compose validly via `∗`
(thanks to duplicable `BlockInfo` + byte-granular `Uninit`). -/
theorem WriteBuf_WriteBuf_same_alloc_entails
    {b : BlockId} {bm : BlockMeta} {off1 off2 : Int64} {n1 n2 : Nat}
    (hrw : bm.perm = .rw) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h01 : 0 ≤ off1.toInt) (h02 : 0 ≤ off2.toInt) :
    BlockInfo b bm ∗ Uninit b off1.toInt.toNat n1 ∗ Uninit b off2.toInt.toNat n2 ⊢
      WriteBuf (.ptr b off1) n1 ∗ WriteBuf (.ptr b off2) n2 := by
  calc BlockInfo b bm ∗ Uninit b off1.toInt.toNat n1 ∗ Uninit b off2.toInt.toNat n2
      ⊢ (BlockInfo b bm ∗ Uninit b off1.toInt.toNat n1) ∗
          (BlockInfo b bm ∗ Uninit b off2.toInt.toNat n2) := by pcm_cancel
    _ ⊢ WriteBuf (.ptr b off1) n1 ∗ WriteBuf (.ptr b off2) n2 :=
          psep_mono (WriteBuf_of_ptr hn1 h01 hrw) (WriteBuf_of_ptr hn2 h02 hrw)

/-! ## 6. NUL-Terminated C String Slices (`CStrSlice`, `OptCStrSlice`) -/

/-- Wide NUL-terminated readable C-string slice at **arbitrary** offset `off` with
fractional permission `q : Frac`. `bs` holds the non-zero payload bytes before the
terminating `0` byte. -/
def CStrSlice (p : Val) (q : Frac) (bs : List UInt8) : PProp :=
  fun h =>
    ∃ (b : BlockId) (off : Int64) (origin : Option PtrOrigin),
      p = .ptr b off origin ∧ PtrOrigin.covers origin off.toInt (bs.length + 1) ∧ 0 ≤ off.toInt ∧ (∀ u ∈ bs, u ≠ 0) ∧
      PointsToRaw b off.toInt.toNat q (bs.map MemByte.byte ++ [MemByte.byte 0]) h

/-- Optional NUL-terminated readable C-string slice: `none` permits `p = .null` (owning
`pemp`), `some bs` asserts `CStrSlice p q bs`. -/
def OptCStrSlice (p : Val) (q : Frac) (bs : Option (List UInt8)) : PProp :=
  match bs with
  | none => ⌜p = .null⌝
  | some s => CStrSlice p q s

theorem OptCStrSlice_null (q : Frac) : pemp ⊢ OptCStrSlice .null q none :=
  ppure_intro rfl

/-- Exact fractional permission splitting and merging on `CStrSlice`. -/
theorem CStrSlice_frac_add {q1 q2 : Frac} (hc : Frac.Compat q1 q2)
    (p : Val) (bs : List UInt8) :
    CStrSlice p (Frac.add q1 q2) bs ⊣⊢ CStrSlice p q1 bs ∗ CStrSlice p q2 bs := by
  intro h
  constructor
  · rintro ⟨b, off, origin, rfl, hcover, h0, hnz, hraw⟩
    obtain ⟨h1, h2, hcm, hop, hraw1, hraw2⟩ :=
      (PointsToRaw_frac_add hc b off.toInt.toNat (bs.map MemByte.byte ++ [MemByte.byte 0])).mp h hraw
    exact ⟨h1, h2, hcm, hop, ⟨b, off, origin, rfl, hcover, h0, hnz, hraw1⟩, ⟨b, off, origin, rfl, hcover, h0, hnz, hraw2⟩⟩
  · rintro ⟨h1, h2, hcm, rfl, ⟨b1, off1, origin1, hp1, hcover1, h01, hnz1, hraw1⟩, ⟨b2, off2, origin2, hp2, _, _, _, hraw2⟩⟩
    rw [hp1] at hp2
    injection hp2 with hb hoff
    subst hb; subst hoff
    have hraw := (PointsToRaw_frac_add hc b1 off1.toInt.toNat
      (bs.map MemByte.byte ++ [MemByte.byte 0])).mpr (Heaplet.op h1 h2) ⟨h1, h2, hcm, rfl, hraw1, hraw2⟩
    exact ⟨b1, off1, origin1, hp1, hcover1, h01, hnz1, hraw⟩

theorem CStrSlice_split_frac (p : Val) (q : Frac) (bs : List UInt8) :
    CStrSlice p q bs ⊣⊢
      CStrSlice p (Frac.split q).1 bs ∗ CStrSlice p (Frac.split q).2 bs := by
  have h := CStrSlice_frac_add (Frac.split_compat q) p bs
  rwa [Frac.split_add q] at h

/-- Concrete `Mem.strlenAt` directly from `PCMSt m (CStrSlice p q bs ∗ R) F`. -/
theorem CStrSlice_strlenAt {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrSlice p q bs ∗ R) F) :
    ∃ b off origin, p = .ptr b off origin ∧ m.strlenAt b off = some bs.length ∧ PtrOrigin.covers origin off.toInt (bs.length + 1) := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, ⟨b, off, origin, hp, hcover, h0, hnz, rfl⟩, _⟩, hH⟩ := hs
  have hH1 := hH.drop_right hc12
  let fullBs := bs.map MemByte.byte ++ [MemByte.byte 0]
  have hlenFull : fullBs.length = bs.length + 1 := by simp [fullBs]
  have eEnd : (Heaplet.bytesSlice b off.toInt.toNat q fullBs).bytes
      (b, off.toInt.toNat + bs.length) = some (q, .byte 0) := by
    rw [bytesSlice_get_local (by omega) (by omega)]
    congr 1; congr 1
    have hsub : off.toInt.toNat + bs.length - off.toInt.toNat = bs.length := Nat.add_sub_cancel_left _ _
    simp only [fullBs, hsub]
    rw [List.getElem_append_right (by simp)]
    simp
  obtain ⟨blk, hlive, hltEnd, hzero⟩ := hH1.byte eEnd
  have hstrBlk : C99.Logic.StrBlk blk off.toInt.toNat bs.length := by
    refine ⟨hltEnd, fun i hi => ?_, hzero⟩
    have ei : (Heaplet.bytesSlice b off.toInt.toNat q fullBs).bytes (b, off.toInt.toNat + i) =
        some (q, .byte (bs[i]'hi)) := by
      rw [bytesSlice_get_local (by omega) (by omega)]
      congr 1; congr 1
      have hsub : off.toInt.toNat + i - off.toInt.toNat = i := Nat.add_sub_cancel_left _ _
      simp only [fullBs, hsub]
      rw [List.getElem_append_left (by simp [hi])]
      simp
    obtain ⟨blkI, hliveI, _, hvI⟩ := hH1.byte ei
    rw [hlive, Option.some.injEq] at hliveI
    subst hliveI
    exact ⟨bs[i]'hi, hvI, hnz (bs[i]'hi) (List.getElem_mem _)⟩
  have hstrlen := C99.Logic.strlenAt_of_block hlive h0 hstrBlk
  rw [int64_ofInt_toInt_self] at hstrlen
  exact ⟨b, off, origin, hp, hstrlen, hcover⟩

/-- Bridge from `CStrSlice` to `C99.Spec.CString`. -/
theorem CStrSlice_to_CString {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrSlice p q bs ∗ R) F) :
    C99.Spec.CString m p := by
  obtain ⟨b, off, origin, hp, hlen, hcover⟩ := CStrSlice_strlenAt hs
  exact ⟨b, off, bs.length, origin, hp, hlen, hcover⟩

/-- Bridge from `OptCStrSlice` to `C99.Spec.OptCString`. -/
theorem OptCStrSlice_to_OptCString {m : Mem} {p : Val} {q : Frac}
    {obs : Option (List UInt8)} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptCStrSlice p q obs ∗ R) F) :
    C99.Spec.OptCString m p := by
  cases obs with
  | none =>
    obtain ⟨_, ⟨_, _, _, rfl, ⟨hp, rfl⟩, _⟩, _⟩ := hs
    exact Or.inl hp
  | some bs =>
    exact Or.inr (CStrSlice_to_CString hs)

/-! ## 7. Aligned Output Cells (`OutCell`, `OptOutCell`) -/

/-- Wide exclusive writable, aligned output cell of C type `ty` at arbitrary aligned
offset `off` (supports stack locals, heap cells, and embedded struct fields). -/
def OutCell (tags : TypeEnv) (p : Val) (ty : CTy) : PProp :=
  fun h =>
    ∃ (b : BlockId) (off : Int64) (bm : BlockMeta) (origin : Option PtrOrigin),
      p = .ptr b off origin ∧ PtrOrigin.covers origin off.toInt (sizeofTy tags ty) ∧ 0 ≤ off.toInt ∧ bm.perm = .rw ∧
      0 < sizeofTy tags ty ∧ 0 < alignofTy tags ty ∧
      off.toInt.toNat + sizeofTy tags ty ≤ bm.size ∧
      (bm.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 ∧
      (BlockInfo b bm ∗ Uninit b off.toInt.toNat (sizeofTy tags ty)) h

/-- Optional aligned output cell: accepts `p = .null` (owning `pemp`) or a valid `OutCell`. -/
def OptOutCell (tags : TypeEnv) (p : Val) (ty : CTy) : PProp :=
  fun h => (p = .null ∧ pemp h) ∨ OutCell tags p ty h

theorem OptOutCell_null (tags : TypeEnv) (ty : CTy) : pemp ⊢ OptOutCell tags .null ty :=
  fun _ hemp => Or.inl ⟨rfl, hemp⟩

/-- Bridge from `OutCell` to `C99.Spec.TypedCell`. -/
theorem OutCell_to_TypedCell {m : Mem} {tags : TypeEnv} {p : Val} {ty : CTy}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OutCell tags p ty ∗ R) F) :
    C99.Spec.TypedCell tags m p ty := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, ⟨b, off, bm, origin, hp, hcover, h0, hrw, hszPos, halPos, hbd, hal, hmb⟩, _⟩, hH⟩ := hs
  obtain ⟨hM, hU, hcMU, rfl, rfl, bs, hP, hB, _, rfl, ⟨hbsLen, rfl⟩, rfl⟩ := hmb
  rw [Heaplet.op_empty_left] at hcMU hc12 hH
  have hH1 := hH.drop_right hc12
  have hHB := hH1.drop_left hcMU
  have hHM := hH1.drop_right hcMU
  have e0 : (Heaplet.bytesSlice b off.toInt.toNat Frac.full bs).bytes (b, off.toInt.toNat) =
      some (Frac.full, bs[0]'(by omega)) := by
    rw [bytesSlice_get_local (Nat.le_refl _) (by omega)]
    simp
  obtain ⟨blk, hlive, _, _⟩ := hHB.byte e0
  have hbm : BlockMeta.ofBlock blk = bm := hHM.meta_eq (by simp [Heaplet.metaOnly]) hlive
  have hperm : blk.perm = .rw := by
    have := congrArg BlockMeta.perm hbm; simpa [BlockMeta.ofBlock, hrw] using this
  have hsz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  have hba : blk.baseAddr = bm.baseAddr := by
    have := congrArg BlockMeta.baseAddr hbm; simpa [BlockMeta.ofBlock] using this
  refine ⟨b, off, blk, origin, hp, hlive, hperm, inBounds_iff.mpr ⟨h0, by omega⟩, hcover,
    isAligned_iff.mpr ⟨h0, halPos, by rw [hba]; exact hal⟩⟩

/-- Bridge from `OptOutCell` to `C99.Spec.OptTypedCell`. -/
theorem OptOutCell_to_OptTypedCell {m : Mem} {tags : TypeEnv} {p : Val} {ty : CTy}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (OptOutCell tags p ty ∗ R) F) :
    C99.Spec.OptTypedCell tags m p ty := by
  obtain ⟨_, ⟨h1, h2, hc12, rfl, hoc, hr⟩, hH⟩ := hs
  rcases hoc with ⟨hp, _⟩ | hcell
  · exact Or.inl hp
  · exact Or.inr (OutCell_to_TypedCell ⟨Heaplet.op h1 h2, ⟨h1, h2, hc12, rfl, hcell, hr⟩, hH⟩)

/-! ## 8. Offset-Addressed Embedded Handles (`EmbeddedHandle`, `HandleAt`, `OptHandleAt`) -/

/-- Offset-addressed handle representation predicate supporting stateful library structs
embedded at **arbitrary non-zero offsets** inside larger caller allocations (e.g.,
`struct Caller { uint8_t hdr[120]; z_stream strm; };`). -/
def EmbeddedHandle (b : BlockId) (off : Int64) (inv : BlockId → Int64 → PProp) : PProp :=
  ⌜0 ≤ off.toInt⌝ ∗ inv b off

/-- Pointer-indexed handle predicate wrapping `EmbeddedHandle` at arbitrary offset `off`. -/
def HandleAt (p : Val) (inv : BlockId → Int64 → PProp) : PProp :=
  pexists fun b => pexists fun off => ⌜p.address? = some (b, off) ∧ PtrOrigin.covers p.ptrOrigin off.toInt 0⌝ ∗ EmbeddedHandle b off inv

/-- Optional (nullable) pointer-indexed handle predicate (`p = .null` owns `pemp`). -/
def OptHandleAt (p : Val) (inv : BlockId → Int64 → PProp) : PProp :=
  fun h => (p = .null ∧ pemp h) ∨ HandleAt p inv h

theorem OptHandleAt_null (inv : BlockId → Int64 → PProp) :
    pemp ⊢ OptHandleAt .null inv :=
  fun _ hemp => Or.inl ⟨rfl, hemp⟩

theorem EmbeddedHandle_intro {b : BlockId} {off : Int64} {inv : BlockId → Int64 → PProp}
    (h0 : 0 ≤ off.toInt) :
    inv b off ⊢ EmbeddedHandle b off inv :=
  psep_pure_intro_left h0 (Entails.refl _)

theorem EmbeddedHandle_elim {b : BlockId} {off : Int64} {inv : BlockId → Int64 → PProp} :
    EmbeddedHandle b off inv ⊢ ⌜0 ≤ off.toInt⌝ ∗ inv b off :=
  Entails.refl _

/-- An `EmbeddedHandle` at offset `off` inside block `b` composes with a sibling `ReadBuf`
residing in the **same** `BlockId b` (e.g. a caller buffer header preceding an embedded
library handle inside one struct). -/
theorem EmbeddedHandle_frame_sibling
    {b : BlockId} {offBuf offH : Int64} {q : Frac} {bs : List MemByte}
    {inv : BlockId → Int64 → PProp}
    (h0Buf : 0 ≤ offBuf.toInt) (h0H : 0 ≤ offH.toInt) :
    PointsToRaw b offBuf.toInt.toNat q bs ∗ inv b offH ⊢
      ReadBuf (.ptr b offBuf) bs.length q bs ∗ EmbeddedHandle b offH inv :=
  psep_mono (ReadBuf_of_ptr h0Buf) (EmbeddedHandle_intro h0H)

end SepLogic.PCM.ApiTemplate
