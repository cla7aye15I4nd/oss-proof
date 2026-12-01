import C99.Proof.Threads
import SepLogic.PCM.Atoms

/-!
# Fractional PCM to C11 Data-Race Freedom Soundness Bridge (`SepLogic.PCM.DRF`)

Layer-2 concurrency proof engine connecting the byte-granular fractional-permission
PCM (`SepLogic.PCM`) directly to the operational C11 Data-Race Freedom definition
(`C99.Sem.ThreadPool.DRFSafe`), adding zero lines to the trusted computing base:

1. **Ownership-to-Footprint Coverage (`Heaplet.coversFootprint`)** and the core
   **Ownership-to-DRF Soundness Theorem (`Heaplet.compat_covers_no_race`)**:
   - Any positive fraction `q ∈ (0, 1]` suffices to cover reads (enabling arbitrary
     concurrent read-only sharing).
   - Exclusive full permission `Frac.full` is required to cover writes.
   - Exclusive deallocation authority `Dealloc` plus `Frac.full` on all bytes `[0, sz)`
     is required to cover block deallocation (`free` / `freeStack`).
   - Compatible heaplets (`Heaplet.Compat h1 h2`) can never cover racing footprints.
2. **N-Way Fractional Sharing (`Heaplet.scaleDiv`) & Global Cohort PCM (`BigCompat` / `bigOp`)**:
   - Splits any read-only heaplet `hTable` into `n` globally PCM-compatible `1/n` reader
     shares while retaining exclusive `deallocPart` for post-join reclamation.
   - Supports frame-focusing (`BigCompat.focus`) and single-thread resource updates
     (`BigCompat.replace`) so each thread is verified in complete isolation against an
     opaque frame `Fr`.
3. **Concurrent Separation Logic DRF Soundness (`ThreadPool.pcm_cohort_drf_safe`)** and
   its **N-Reader Shared-Table Corollary (`ThreadPool.pcm_shared_readonly_table_drf_safe`)**:
   - Lifts local single-thread PCM verification to multi-thread arbitrary-interleaving
     `ThreadPool.DRFSafe` plus full post-join ownership recovery for subsequent `free`.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof

/-! ## 1. Ownership-to-Footprint Coverage & `compat_covers_no_race` -/

/-- A heaplet `h` covers an `AccessFootprint` `fp` if:
- every read byte `(b, off)` is owned at some positive fraction `q` with in-bounds metadata,
- every written byte `(b, off)` is owned at exclusive `Frac.full` with in-bounds metadata,
- every freed block `b` carries exclusive `dealloc b = some (sz, kd)`, agreeing metadata
  `bm.size = sz`, and exclusive `Frac.full` on every byte `off < sz`. -/
def Heaplet.coversFootprint (h : Heaplet) (fp : AccessFootprint) : Prop :=
  (∀ b off, fp.reads b off →
    (∃ q v, h.bytes (b, off) = some (q, v)) ∧
    (∃ bm, h.blockMeta b = some bm ∧ off < bm.size)) ∧
  (∀ b off, fp.writes b off →
    (∃ v, h.bytes (b, off) = some (Frac.full, v)) ∧
    (∃ bm, h.blockMeta b = some bm ∧ off < bm.size)) ∧
  (∀ b, fp.frees b →
    ∃ sz kd bm, h.dealloc b = some (sz, kd) ∧
      h.blockMeta b = some bm ∧ bm.size = sz ∧
      ∀ off < sz, ∃ v, h.bytes (b, off) = some (Frac.full, v))

namespace Heaplet

private theorem compat_no_write_conflict {h1 h2 : Heaplet} {fp1 fp2 : AccessFootprint}
    (hc : Compat h1 h2) (h1c : h1.coversFootprint fp1) (h2c : h2.coversFootprint fp2)
    {b : BlockId} {off : Nat}
    (hw1 : fp1.writes b off) (hrw2 : fp2.reads b off ∨ fp2.writes b off) : False := by
  obtain ⟨⟨v1, hb1⟩, _⟩ := h1c.2.1 b off hw1
  rcases hrw2 with hr2 | hw2
  · obtain ⟨⟨q2, v2, hb2⟩, _⟩ := h2c.1 b off hr2
    exact Frac.not_compat_full_left q2 (hc.1 (b, off) Frac.full v1 q2 v2 hb1 hb2).1
  · obtain ⟨⟨v2, hb2⟩, _⟩ := h2c.2.1 b off hw2
    exact Frac.not_compat_full_left Frac.full (hc.1 (b, off) Frac.full v1 Frac.full v2 hb1 hb2).1

private theorem compat_no_free_conflict {h1 h2 : Heaplet} {fp1 fp2 : AccessFootprint}
    (hc : Compat h1 h2) (h1c : h1.coversFootprint fp1) (h2c : h2.coversFootprint fp2)
    {b : BlockId} (hf1 : fp1.frees b) (ht2 : fp2.touchesBlock b) : False := by
  obtain ⟨sz, kd, bm1, hd1, hm1, hsz1, hfull1⟩ := h1c.2.2 b hf1
  rcases ht2 with ⟨off, hr2⟩ | ⟨off, hw2⟩ | hf2
  · obtain ⟨⟨q2, v2, hb2⟩, ⟨bm2, hm2, hlt2⟩⟩ := h2c.1 b off hr2
    have hbm : bm1 = bm2 := hc.2.1 b bm1 bm2 hm1 hm2
    subst hbm
    obtain ⟨v1, hb1⟩ := hfull1 off (by omega)
    exact Frac.not_compat_full_left q2 (hc.1 (b, off) Frac.full v1 q2 v2 hb1 hb2).1
  · obtain ⟨⟨v2, hb2⟩, ⟨bm2, hm2, hlt2⟩⟩ := h2c.2.1 b off hw2
    have hbm : bm1 = bm2 := hc.2.1 b bm1 bm2 hm1 hm2
    subst hbm
    obtain ⟨v1, hb1⟩ := hfull1 off (by omega)
    exact Frac.not_compat_full_left Frac.full (hc.1 (b, off) Frac.full v1 Frac.full v2 hb1 hb2).1
  · obtain ⟨_, _, _, hd2, _, _, _⟩ := h2c.2.2 b hf2
    rcases hc.2.2 b with h1n | h2n
    · rw [hd1] at h1n; cases h1n
    · rw [hd2] at h2n; cases h2n

/-- **Core Ownership-to-DRF Soundness Theorem**:
if two heaplets are PCM-compatible (`Heaplet.Compat h1 h2`) and cover footprints
`fp1` and `fp2`, then `fp1` and `fp2` cannot have a C11 data race. -/
theorem compat_covers_no_race {h1 h2 : Heaplet} {fp1 fp2 : AccessFootprint}
    (hc : Compat h1 h2) (h1c : h1.coversFootprint fp1) (h2c : h2.coversFootprint fp2) :
    ¬ fp1.racesWith fp2 := by
  rintro (⟨b, off, ⟨hw1, hrw2⟩ | ⟨hw2, hrw1⟩⟩ | ⟨b, ⟨hf1, ht2⟩ | ⟨hf2, ht1⟩⟩)
  · exact compat_no_write_conflict hc h1c h2c hw1 hrw2
  · exact compat_no_write_conflict hc.symm h2c h1c hw2 hrw1
  · exact compat_no_free_conflict hc h1c h2c hf1 ht2
  · exact compat_no_free_conflict hc.symm h2c h1c hf2 ht1

theorem coversFootprint_empty (h : Heaplet) : h.coversFootprint .empty :=
  ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ h => False.elim h⟩

theorem coversFootprint_mono {h : Heaplet} {fp1 fp2 : AccessFootprint}
    (hsub : fp1.Subset fp2) (hc : h.coversFootprint fp2) : h.coversFootprint fp1 :=
  ⟨fun b o hr => hc.1 b o (hsub.1 b o hr),
   fun b o hw => hc.2.1 b o (hsub.2.1 b o hw),
   fun b hf => hc.2.2 b (hsub.2.2 b hf)⟩

theorem coversFootprint_union {h : Heaplet} {fp1 fp2 : AccessFootprint}
    (h1 : h.coversFootprint fp1) (h2 : h.coversFootprint fp2) :
    h.coversFootprint (fp1.union fp2) :=
  ⟨fun b o hr => hr.elim (h1.1 b o) (h2.1 b o),
   fun b o hw => hw.elim (h1.2.1 b o) (h2.2.1 b o),
   fun b hf => hf.elim (h1.2.2 b) (h2.2.2 b)⟩

theorem coversFootprint_unionList {h : Heaplet} {fps : List AccessFootprint}
    (hall : ∀ fp ∈ fps, h.coversFootprint fp) :
    h.coversFootprint (.unionList fps) := by
  induction fps with
  | nil => exact coversFootprint_empty h
  | cons fp rest ih =>
    exact coversFootprint_union (hall fp List.mem_cons_self)
      (ih fun g hg => hall g (List.mem_cons_of_mem fp hg))

private theorem op_bytes_of_some_left {h1 h2 : Heaplet} {p : BlockId × Nat} {q : Frac} {v : MemByte}
    (hb : h1.bytes p = some (q, v)) : ∃ q', (op h1 h2).bytes p = some (q', v) := by
  simp only [op, hb]
  cases h2.bytes p with
  | none => exact ⟨q, rfl⟩
  | some pv2 => exact ⟨Frac.add q pv2.1, rfl⟩

private theorem op_bytes_full_left {h1 h2 : Heaplet} (hc : Compat h1 h2)
    {p : BlockId × Nat} {v : MemByte} (hb : h1.bytes p = some (Frac.full, v)) :
    (op h1 h2).bytes p = some (Frac.full, v) := by
  simp only [op, hb]
  cases e2 : h2.bytes p with
  | none => rfl
  | some pv2 => exact False.elim (Frac.not_compat_full_left pv2.1 (hc.1 p Frac.full v pv2.1 pv2.2 hb e2).1)

theorem coversFootprint_op_left {h1 h2 : Heaplet} {fp : AccessFootprint}
    (hc : Compat h1 h2) (h1c : h1.coversFootprint fp) :
    (op h1 h2).coversFootprint fp := by
  refine ⟨?_, ?_, ?_⟩
  · intro b o hr
    obtain ⟨⟨q, v, hb⟩, ⟨bm, hm, hlt⟩⟩ := h1c.1 b o hr
    obtain ⟨q', hb'⟩ := op_bytes_of_some_left (h2 := h2) hb
    exact ⟨⟨q', v, hb'⟩, ⟨bm, by simp [op, hm], hlt⟩⟩
  · intro b o hw
    obtain ⟨⟨v, hb⟩, ⟨bm, hm, hlt⟩⟩ := h1c.2.1 b o hw
    exact ⟨⟨v, op_bytes_full_left hc hb⟩, ⟨bm, by simp [op, hm], hlt⟩⟩
  · intro b hf
    obtain ⟨sz, kd, bm, hd, hm, hsz, hfull⟩ := h1c.2.2 b hf
    refine ⟨sz, kd, bm, by simp [op, hd], by simp [op, hm], hsz, fun o ho => ?_⟩
    obtain ⟨v, hb⟩ := hfull o ho
    exact ⟨v, op_bytes_full_left hc hb⟩

theorem coversFootprint_op_right {h1 h2 : Heaplet} {fp : AccessFootprint}
    (hc : Compat h1 h2) (h2c : h2.coversFootprint fp) :
    (op h1 h2).coversFootprint fp := by
  rw [op_comm hc]
  exact coversFootprint_op_left hc.symm h2c

/-! ### Atom & Representation-Predicate Bridges to `coversFootprint` -/

theorem coversFootprint_readRange_of_blockInfo_pointsToRaw
    {h : Heaplet} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List MemByte}
    (hp : (BlockInfo b bm ∗ PointsToRaw b o q bs) h)
    (hbd : o + bs.length ≤ bm.size) :
    h.coversFootprint (.readRange b o bs.length) := by
  obtain ⟨hM, hB, _, rfl, rfl, rfl⟩ := hp
  refine ⟨?_, fun _ _ h => False.elim h, fun _ h => False.elim h⟩
  rintro x i ⟨rfl, hlo, hhi⟩
  refine ⟨⟨q, bs[i - o]'(by omega), ?_⟩, ⟨bm, by simp [op, metaOnly], by omega⟩⟩
  simp only [op, metaOnly, bytesSlice]
  have hcond : x = x ∧ o ≤ i ∧ i < o + bs.length := ⟨rfl, hlo, hhi⟩
  simp [hcond]

theorem coversFootprint_writeRange_of_blockInfo_pointsToRaw
    {h : Heaplet} {b o : Nat} {bm : BlockMeta} {bs : List MemByte}
    (hp : (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs) h)
    (hbd : o + bs.length ≤ bm.size) :
    h.coversFootprint (.writeRange b o bs.length) := by
  obtain ⟨hM, hB, _, rfl, rfl, rfl⟩ := hp
  refine ⟨fun _ _ h => False.elim h, ?_, fun _ h => False.elim h⟩
  rintro x i ⟨rfl, hlo, hhi⟩
  refine ⟨⟨bs[i - o]'(by omega), ?_⟩, ⟨bm, by simp [op, metaOnly], by omega⟩⟩
  simp only [op, metaOnly, bytesSlice]
  have hcond : x = x ∧ o ≤ i ∧ i < o + bs.length := ⟨rfl, hlo, hhi⟩
  simp [hcond]

theorem coversFootprint_readRange_of_pointsTo
    {tags : TypeEnv} {h : Heaplet} {b o : Nat} {q : Frac} {ty : CTy} {v : Val}
    (hp : PointsTo tags b o q ty v h) :
    h.coversFootprint (.readRange b o (sizeofTy tags ty)) := by
  obtain ⟨bm, bs, h1, h2, _, rfl, ⟨⟨henc, _, hbd⟩, rfl⟩, hMB⟩ := hp
  rw [op_empty_left]
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  rw [← hlen]
  exact coversFootprint_readRange_of_blockInfo_pointsToRaw hMB hbd

theorem coversFootprint_writeRange_of_pointsTo
    {tags : TypeEnv} {h : Heaplet} {b o : Nat} {ty : CTy} {v : Val}
    (hp : PointsTo tags b o Frac.full ty v h) :
    h.coversFootprint (.writeRange b o (sizeofTy tags ty)) := by
  obtain ⟨bm, bs, h1, h2, _, rfl, ⟨⟨henc, _, hbd⟩, rfl⟩, hMB⟩ := hp
  rw [op_empty_left]
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  rw [← hlen]
  exact coversFootprint_writeRange_of_blockInfo_pointsToRaw hMB hbd

theorem coversFootprint_freeBlock_of_dealloc
    {h : Heaplet} {b sz : Nat} {kd : AllocKind} {bm : BlockMeta} {bs : List MemByte}
    (hp : (Dealloc b sz kd ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs) h)
    (hsz : bm.size = sz) (hlen : bs.length = sz) :
    h.coversFootprint (.freeBlock b) := by
  obtain ⟨_, _, _, rfl, rfl, _, _, _, rfl, rfl, rfl⟩ := hp
  refine ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, ?_⟩
  rintro x rfl
  refine ⟨sz, kd, bm, by simp [op, deallocOnly], by simp [op, deallocOnly, metaOnly], hsz, ?_⟩
  intro off hoff
  refine ⟨bs[off]'(by omega), ?_⟩
  dsimp only [op, deallocOnly, metaOnly, bytesSlice]
  split
  · simp
  · next h => exact absurd ⟨rfl, Nat.zero_le _, by omega⟩ h

theorem coversFootprint_ofBlock_readRange (b : BlockId) (blk : Block) {o n : Nat}
    (hbd : o + n ≤ blk.size) :
    (ofBlock b blk).coversFootprint (.readRange b o n) := by
  refine ⟨?_, fun _ _ h => False.elim h, fun _ h => False.elim h⟩
  rintro x i ⟨rfl, _, hhi⟩
  exact ⟨⟨Frac.full, blk.bytes i, by simp [ofBlock, show i < blk.size by omega]⟩,
    ⟨BlockMeta.ofBlock blk, by simp [ofBlock], by show i < blk.size; omega⟩⟩

theorem coversFootprint_ofBlock_writeRange (b : BlockId) (blk : Block) {o n : Nat}
    (hbd : o + n ≤ blk.size) :
    (ofBlock b blk).coversFootprint (.writeRange b o n) := by
  refine ⟨fun _ _ h => False.elim h, ?_, fun _ h => False.elim h⟩
  rintro x i ⟨rfl, _, hhi⟩
  exact ⟨⟨blk.bytes i, by simp [ofBlock, show i < blk.size by omega]⟩,
    ⟨BlockMeta.ofBlock blk, by simp [ofBlock], by show i < blk.size; omega⟩⟩

theorem coversFootprint_ofBlock_freeBlock (b : BlockId) (blk : Block) :
    (ofBlock b blk).coversFootprint (.freeBlock b) := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, ?_⟩
  rintro x rfl
  exact ⟨blk.size, blk.kind, BlockMeta.ofBlock blk, by simp [ofBlock], by simp [ofBlock], rfl,
    fun o ho => ⟨blk.bytes o, by simp [ofBlock, ho]⟩⟩

end Heaplet

/-! ## 2. N-Way Fractional Scaling (`Frac.scaleRatio`, `Heaplet.scaleDiv`) -/

namespace Frac

/-- Scaled fraction `(k / n) * q` for `0 < k ≤ n`. -/
def scaleRatio (q : Frac) (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) : Frac :=
  mkNorm (k * q.num) (n * q.den) (Nat.mul_pos hk q.numPos) (Nat.mul_le_mul hkn q.numLeDen)

theorem scaleRatio_cross (q : Frac) (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) :
    (scaleRatio q k n hk hkn).num * (n * q.den) = k * q.num * (scaleRatio q k n hk hkn).den :=
  mkNorm_cross (k * q.num) (n * q.den) (Nat.mul_pos hk q.numPos) (Nat.mul_le_mul hkn q.numLeDen)

theorem divNat_cross (q : Frac) (n : Nat) (hn : 0 < n) :
    (divNat q n hn).num * (n * q.den) = q.num * (divNat q n hn).den :=
  mkNorm_cross q.num (n * q.den) q.numPos (Nat.le_trans q.numLeDen (Nat.le_mul_of_pos_left q.den hn))

theorem scaleRatio_one (q : Frac) (n : Nat) (hn : 0 < n) :
    scaleRatio q 1 n (Nat.succ_pos 0) hn = divNat q n hn := by
  apply eq_of_cross_mul
  have hd : 0 < n * q.den := Nat.mul_pos hn q.denPos
  apply Nat.eq_of_mul_eq_mul_right hd
  have h1 := scaleRatio_cross q 1 n (Nat.succ_pos 0) hn
  have h2 := divNat_cross q n hn
  calc (scaleRatio q 1 n (Nat.succ_pos 0) hn).num * (divNat q n hn).den * (n * q.den)
      = (scaleRatio q 1 n (Nat.succ_pos 0) hn).num * (n * q.den) * (divNat q n hn).den := by
          rw [Nat.mul_right_comm]
    _ = q.num * (scaleRatio q 1 n (Nat.succ_pos 0) hn).den * (divNat q n hn).den := by
          rw [h1, Nat.one_mul]
    _ = q.num * (divNat q n hn).den * (scaleRatio q 1 n (Nat.succ_pos 0) hn).den := by
          rw [Nat.mul_right_comm]
    _ = (divNat q n hn).num * (n * q.den) * (scaleRatio q 1 n (Nat.succ_pos 0) hn).den := by
          rw [h2]
    _ = (divNat q n hn).num * (scaleRatio q 1 n (Nat.succ_pos 0) hn).den * (n * q.den) := by
          rw [Nat.mul_right_comm]

theorem scaleRatio_self (q : Frac) (n : Nat) (hn : 0 < n) :
    scaleRatio q n n hn (Nat.le_refl n) = q := by
  apply eq_of_cross_mul
  apply Nat.eq_of_mul_eq_mul_left hn
  have h1 := scaleRatio_cross q n n hn (Nat.le_refl n)
  calc n * ((scaleRatio q n n hn (Nat.le_refl n)).num * q.den)
      = (scaleRatio q n n hn (Nat.le_refl n)).num * (n * q.den) := by ac_rfl
    _ = n * q.num * (scaleRatio q n n hn (Nat.le_refl n)).den := h1
    _ = n * (q.num * (scaleRatio q n n hn (Nat.le_refl n)).den) := by ac_rfl

theorem compat_divNat_scaleRatio (q : Frac) {k n : Nat} (hk : 0 < k) (hkn : k + 1 ≤ n) :
    Compat (divNat q n (by omega)) (scaleRatio q k n hk (by omega)) := by
  unfold Compat
  let d := divNat q n (by omega)
  let s := scaleRatio q k n hk (by omega)
  have hnd : 0 < n * q.den := Nat.mul_pos (by omega) q.denPos
  apply Nat.le_of_mul_le_mul_right _ hnd
  have hd : d.num * (n * q.den) = q.num * d.den := divNat_cross q n (by omega)
  have hs : s.num * (n * q.den) = k * q.num * s.den := scaleRatio_cross q k n hk (by omega)
  have hlhs : (d.num * s.den + s.num * d.den) * (n * q.den) =
      (k + 1) * q.num * (d.den * s.den) := by
    rw [Nat.add_mul]
    have t1 : d.num * s.den * (n * q.den) = q.num * (d.den * s.den) := by
      calc d.num * s.den * (n * q.den)
          = d.num * (n * q.den) * s.den := by rw [Nat.mul_right_comm]
        _ = q.num * d.den * s.den := by rw [hd]
        _ = q.num * (d.den * s.den) := by ac_rfl
    have t2 : s.num * d.den * (n * q.den) = k * q.num * (d.den * s.den) := by
      calc s.num * d.den * (n * q.den)
          = s.num * (n * q.den) * d.den := by rw [Nat.mul_right_comm]
        _ = k * q.num * s.den * d.den := by rw [hs]
        _ = k * q.num * (d.den * s.den) := by ac_rfl
    rw [t1, t2]
    have hadd : q.num * (d.den * s.den) + k * q.num * (d.den * s.den) =
        (1 + k) * q.num * (d.den * s.den) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [hadd, Nat.add_comm 1 k]
  have hrhs : d.den * s.den * (n * q.den) = n * q.den * (d.den * s.den) := Nat.mul_comm _ _
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hkn q.numLeDen)

theorem add_divNat_scaleRatio (q : Frac) {k n : Nat} (hk : 0 < k) (hkn : k + 1 ≤ n) :
    add (divNat q n (by omega)) (scaleRatio q k n hk (by omega)) =
      scaleRatio q (k + 1) n (Nat.succ_pos k) hkn := by
  let d := divNat q n (by omega)
  let s := scaleRatio q k n hk (by omega)
  let t := scaleRatio q (k + 1) n (Nat.succ_pos k) hkn
  have hc : Compat d s := compat_divNat_scaleRatio q hk hkn
  have hcr := add_cross hc
  have hd : d.num * (n * q.den) = q.num * d.den := divNat_cross q n (by omega)
  have hs : s.num * (n * q.den) = k * q.num * s.den := scaleRatio_cross q k n hk (by omega)
  have ht : t.num * (n * q.den) = (k + 1) * q.num * t.den := scaleRatio_cross q (k + 1) n (Nat.succ_pos k) hkn
  apply eq_of_cross_mul
  have hpos : 0 < n * q.den * (d.den * s.den) :=
    Nat.mul_pos (Nat.mul_pos (by omega) q.denPos) (Nat.mul_pos d.denPos s.denPos)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hL : (add d s).num * t.den * (n * q.den * (d.den * s.den)) =
      (k + 1) * q.num * (d.den * s.den) * (add d s).den * t.den := by
    calc (add d s).num * t.den * (n * q.den * (d.den * s.den))
        = (add d s).num * (d.den * s.den) * (n * q.den) * t.den := by ac_rfl
      _ = (d.num * s.den + s.num * d.den) * (add d s).den * (n * q.den) * t.den := by rw [hcr]
      _ = ((d.num * (n * q.den)) * s.den + (s.num * (n * q.den)) * d.den) * (add d s).den * t.den := by
            have h1 : (d.num * s.den + s.num * d.den) * (add d s).den * (n * q.den) =
                (d.num * s.den * (n * q.den) + s.num * d.den * (n * q.den)) * (add d s).den := by
              rw [Nat.mul_right_comm, Nat.add_mul]
            rw [h1]
            congr 2; congr 1
            · ac_rfl
            · ac_rfl
      _ = (q.num * d.den * s.den + k * q.num * s.den * d.den) * (add d s).den * t.den := by
            rw [hd, hs]
      _ = (k + 1) * q.num * (d.den * s.den) * (add d s).den * t.den := by
            have hsum : q.num * d.den * s.den + k * q.num * s.den * d.den =
                (k + 1) * q.num * (d.den * s.den) := by
              have a1 : q.num * d.den * s.den = 1 * q.num * (d.den * s.den) := by
                rw [Nat.one_mul, Nat.mul_assoc]
              have a2 : k * q.num * s.den * d.den = k * q.num * (d.den * s.den) := by ac_rfl
              rw [a1, a2, ← Nat.add_mul, ← Nat.add_mul, Nat.add_comm 1 k]
            rw [hsum]
  have hR : t.num * (add d s).den * (n * q.den * (d.den * s.den)) =
      (k + 1) * q.num * (d.den * s.den) * (add d s).den * t.den := by
    calc t.num * (add d s).den * (n * q.den * (d.den * s.den))
        = t.num * (n * q.den) * (d.den * s.den) * (add d s).den := by ac_rfl
      _ = (k + 1) * q.num * t.den * (d.den * s.den) * (add d s).den := by rw [ht]
      _ = (k + 1) * q.num * (d.den * s.den) * (add d s).den * t.den := by ac_rfl
  exact hL.trans hR.symm

end Frac

namespace Heaplet

/-- Scale every byte permission in `h` by `k / n` (`0 < k ≤ n`), preserving duplicable
`blockMeta` and dropping exclusive `dealloc` tokens. -/
def scaleRatio (h : Heaplet) (k n : Nat) (hk : 0 < k) (hkn : k ≤ n) : Heaplet where
  bytes := fun p => (h.bytes p).map fun (q, v) => (Frac.scaleRatio q k n hk hkn, v)
  blockMeta := h.blockMeta
  dealloc := fun _ => none

/-- Scale every byte permission in `h` by `1 / n` (`0 < n`), yielding a reader share
that composes cleanly across `n` concurrent threads. -/
def scaleDiv (h : Heaplet) (n : Nat) (hn : 0 < n) : Heaplet where
  bytes := fun p => (h.bytes p).map fun (q, v) => (Frac.divNat q n hn, v)
  blockMeta := h.blockMeta
  dealloc := fun _ => none

/-- Byte and metadata portion of `h`, with deallocation tokens removed. -/
def stripDealloc (h : Heaplet) : Heaplet where
  bytes := h.bytes
  blockMeta := h.blockMeta
  dealloc := fun _ => none

/-- Exclusive deallocation-token portion of `h`, held back while readers share `h.stripDealloc`. -/
def deallocPart (h : Heaplet) : Heaplet where
  bytes := fun _ => none
  blockMeta := fun _ => none
  dealloc := h.dealloc

theorem compat_deallocPart_stripDealloc (h : Heaplet) :
    Compat h.deallocPart h.stripDealloc :=
  ⟨fun _ _ _ _ _ h1 => (by cases h1), fun _ _ _ h1 => (by cases h1), fun _ => .inr rfl⟩

theorem op_deallocPart_stripDealloc (h : Heaplet) :
    op h.deallocPart h.stripDealloc = h := by
  apply ext
  · funext p; rfl
  · funext b; rfl
  · funext b; simp only [op, deallocPart, stripDealloc]; cases h.dealloc b <;> rfl

theorem scaleRatio_one (h : Heaplet) (n : Nat) (hn : 0 < n) :
    h.scaleRatio 1 n (Nat.succ_pos 0) hn = h.scaleDiv n hn := by
  apply ext
  · funext p
    simp only [scaleRatio, scaleDiv]
    cases h.bytes p with
    | none => rfl
    | some pv => simp [Frac.scaleRatio_one]
  · rfl
  · rfl

theorem scaleRatio_self (h : Heaplet) (n : Nat) (hn : 0 < n) :
    h.scaleRatio n n hn (Nat.le_refl n) = h.stripDealloc := by
  apply ext
  · funext p
    simp only [scaleRatio, stripDealloc]
    cases h.bytes p with
    | none => rfl
    | some pv => simp [Frac.scaleRatio_self]
  · rfl
  · rfl

theorem compat_scaleDiv_scaleRatio (h : Heaplet) {k n : Nat} (hk : 0 < k) (hkn : k + 1 ≤ n) :
    Compat (h.scaleDiv n (by omega)) (h.scaleRatio k n hk (by omega)) := by
  refine ⟨?_, ?_, fun _ => .inl rfl⟩
  · intro p q1 v1 q2 v2 e1 e2
    simp only [scaleDiv, scaleRatio] at e1 e2
    cases ep : h.bytes p with
    | none => simp [ep] at e1
    | some pv =>
      simp only [ep, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨Frac.compat_divNat_scaleRatio pv.1 hk hkn, rfl⟩
  · intro b m1 m2 e1 e2
    simp only [scaleDiv, scaleRatio] at e1 e2
    rw [e1, Option.some.injEq] at e2
    exact e2

theorem op_scaleDiv_scaleRatio (h : Heaplet) {k n : Nat} (hk : 0 < k) (hkn : k + 1 ≤ n) :
    op (h.scaleDiv n (by omega)) (h.scaleRatio k n hk (by omega)) =
      h.scaleRatio (k + 1) n (Nat.succ_pos k) hkn := by
  apply ext
  · funext p
    simp only [op, scaleDiv, scaleRatio]
    cases h.bytes p with
    | none => rfl
    | some pv => simp [Frac.add_divNat_scaleRatio pv.1 hk hkn]
  · funext b
    simp only [op, scaleDiv, scaleRatio]
    cases h.blockMeta b <;> rfl
  · rfl

/-- Any read-only footprint covered by `h` remains covered by each `1/n` reader share `h.scaleDiv n hn`. -/
theorem coversFootprint_scaleDiv_of_readOnly {h : Heaplet} {fp : AccessFootprint}
    (hc : h.coversFootprint fp) (hro : fp.IsReadOnly) (n : Nat) (hn : 0 < n) :
    (h.scaleDiv n hn).coversFootprint fp := by
  refine ⟨?_, fun b o hw => False.elim (hro.1 b o hw), fun b hf => False.elim (hro.2 b hf)⟩
  intro b o hr
  obtain ⟨⟨q, v, hb⟩, ⟨bm, hm, hlt⟩⟩ := hc.1 b o hr
  exact ⟨⟨Frac.divNat q n hn, v, by simp [scaleDiv, hb]⟩, ⟨bm, hm, hlt⟩⟩

/-! ## 3. Multi-Thread PCM Cohorts (`bigOp`, `BigCompat`, `bigOpExcept`) -/

/-- Iterated PCM composition of a list of thread heaplets. -/
def bigOp : List Heaplet → Heaplet
  | [] => empty
  | h :: hs => op h (bigOp hs)

/-- Global PCM compatibility of a list of thread heaplets: every heaplet is compatible
with the composition of all subsequent heaplets. -/
def BigCompat : List Heaplet → Prop
  | [] => True
  | h :: hs => Compat h (bigOp hs) ∧ BigCompat hs

/-- Composition of all heaplets in `hs` EXCEPT slot `i` (the sibling frame for thread `i`). -/
def bigOpExcept : List Heaplet → Nat → Heaplet
  | [], _ => empty
  | _ :: hs, 0 => bigOp hs
  | h :: hs, i + 1 => op h (bigOpExcept hs i)

/-- **Frame Focusing**: isolate thread `i`'s heaplet against its sibling cohort `bigOpExcept hs i`. -/
theorem BigCompat.focus :
    ∀ {hs : List Heaplet} {i : Nat} (_ : i < hs.length),
      BigCompat hs →
      Compat hs[i] (bigOpExcept hs i) ∧ op hs[i] (bigOpExcept hs i) = bigOp hs
  | [], _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | h :: rest, 0, _, ⟨hc, _⟩ => ⟨hc, rfl⟩
  | h :: rest, k + 1, hi, ⟨hcH, hbcRest⟩ => by
    have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨hcK, heqK⟩ := BigCompat.focus hk hbcRest
    rw [← heqK] at hcH
    obtain ⟨hcHK, hcHK_ex⟩ := compat_op_right hcK hcH
    rw [op_comm hcHK] at hcHK_ex
    have ⟨_, hcK_hex⟩ := compat_op_left hcHK.symm hcHK_ex
    refine ⟨hcK_hex, ?_⟩
    show op rest[k] (op h (bigOpExcept rest k)) = op h (bigOp rest)
    rw [op_left_comm hcHK.symm, heqK]

/-- **Single-Thread Update**: after thread `i` updates its heaplet from `hs[i]` to `h'`
while staying compatible with its sibling cohort `bigOpExcept hs i`, the entire updated
cohort `hs.set i h'` remains globally `BigCompat`! -/
theorem BigCompat.replace :
    ∀ {hs : List Heaplet} {i : Nat} (_ : i < hs.length) {h' : Heaplet},
      BigCompat hs →
      Compat h' (bigOpExcept hs i) →
      BigCompat (hs.set i h') ∧ bigOp (hs.set i h') = op h' (bigOpExcept hs i)
  | [], _, hi, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: rest, 0, _, h', ⟨_, hbcRest⟩, hc' =>
    ⟨⟨hc', hbcRest⟩, rfl⟩
  | h :: rest, k + 1, hi, h', ⟨hcH, hbcRest⟩, hc' => by
    have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨hcK, heqK⟩ := BigCompat.focus hk hbcRest
    rw [← heqK] at hcH
    obtain ⟨hcHK, hcHK_ex⟩ := compat_op_right hcK hcH
    have hcH_ex : Compat h (bigOpExcept rest k) := (compat_op_mono_left hcHK hcHK_ex).1
    obtain ⟨hc'H, hc'H_ex⟩ := compat_op_right hcH_ex hc'
    rw [op_comm hc'H] at hc'H_ex
    obtain ⟨hc'_ex, hcH_h'ex⟩ := compat_op_left hc'H.symm hc'H_ex
    obtain ⟨hbcRest', heqRest'⟩ := BigCompat.replace hk hbcRest hc'_ex
    refine ⟨⟨?_, hbcRest'⟩, ?_⟩
    · show Compat h (bigOp (rest.set k h'))
      rw [heqRest']; exact hcH_h'ex
    · show op h (bigOp (rest.set k h')) = op h' (op h (bigOpExcept rest k))
      rw [heqRest', op_left_comm hc'H.symm]

theorem BigCompat.compat_of_compat_bigOp {hs : List Heaplet} {a : Heaplet}
    (hbc : BigCompat hs) (hc : Compat a (bigOp hs)) {i : Nat} (hi : i < hs.length) :
    Compat a hs[i] := by
  obtain ⟨hcI, heqI⟩ := BigCompat.focus hi hbc
  rw [← heqI] at hc
  exact (compat_op_right hcI hc).1

/-- Global `BigCompat` implies pairwise compatibility between every pair of distinct slots. -/
theorem BigCompat.pairwise :
    ∀ {hs : List Heaplet} (_ : BigCompat hs) {i j : Nat}
      (_ : i < hs.length) (_ : j < hs.length) (_ : i ≠ j),
      Compat hs[i] hs[j]
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | h :: rest, ⟨hc, hbcRest⟩, i, j, hi, hj, hne => by
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ kj =>
        exact BigCompat.compat_of_compat_bigOp hbcRest hc (Nat.lt_of_succ_lt_succ hj)
    | succ ki =>
      cases j with
      | zero =>
        exact (BigCompat.compat_of_compat_bigOp hbcRest hc (Nat.lt_of_succ_lt_succ hi)).symm
      | succ kj =>
        exact BigCompat.pairwise hbcRest (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

/-- Pointwise combination of two mutually compatible `BigCompat` cohorts. -/
theorem BigCompat.zipWith_op :
    ∀ {as bs : List Heaplet},
      as.length = bs.length →
      BigCompat as →
      BigCompat bs →
      Compat (bigOp as) (bigOp bs) →
      BigCompat (List.zipWith op as bs) ∧
        bigOp (List.zipWith op as bs) = op (bigOp as) (bigOp bs)
  | [], [], _, _, _, _ => ⟨trivial, (op_empty_left empty).symm⟩
  | a :: as, b :: bs, hlen, ⟨hcA, hbcA⟩, ⟨hcB, hbcB⟩, hcAB => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    obtain ⟨hcA_b, hcA_b_bs⟩ := compat_op_left hcA hcAB
    -- Extract pairwise pieces from `Compat (op a (bigOp as)) (op b (bigOp bs))`
    have hc_a_bBs : Compat a (op b (bigOp bs)) := (compat_op_mono_left hcA hcAB).1
    obtain ⟨hc_ab, hc_ab_bs⟩ := compat_op_right hcB hc_a_bBs
    have hc_as_bBs : Compat (bigOp as) (op b (bigOp bs)) := hcA_b
    obtain ⟨hc_as_b, hc_asb_bs⟩ := compat_op_right hcB hc_as_bBs
    have hc_as_bs : Compat (bigOp as) (bigOp bs) := (compat_op_mono_left hc_as_b hc_asb_bs).1
    obtain ⟨hbcZ, heqZ⟩ := BigCompat.zipWith_op hlen' hbcA hbcB hc_as_bs
    -- Show `Compat (op a b) (op (bigOp as) (bigOp bs))`
    have hc_a_asB : Compat a (op (bigOp as) b) := by
      have hc1 : Compat (op a (bigOp as)) b := (compat_op_right hcB hcAB).1
      exact (compat_op_left hcA hc1).2
    have hc_ab_as : Compat (op a b) (bigOp as) := by
      rw [op_comm hc_as_b] at hc_a_asB
      exact (compat_op_right hc_as_b.symm hc_a_asB).2
    have hc_ab_asBs : Compat (op a b) (op (bigOp as) (bigOp bs)) := by
      have hc1 : Compat (op (op a (bigOp as)) b) (bigOp bs) := (compat_op_right hcB hcAB).2
      have hre : op (op a (bigOp as)) b = op (op a b) (bigOp as) := by
        rw [op_assoc, op_comm hc_as_b, ← op_assoc]
      rw [hre] at hc1
      exact (compat_op_left hc_ab_as hc1).2
    refine ⟨⟨by rw [heqZ]; exact hc_ab_asBs, hbcZ⟩, ?_⟩
    show op (op a b) (bigOp (List.zipWith op as bs)) = op (op a (bigOp as)) (op b (bigOp bs))
    rw [heqZ, op_assoc, op_left_comm hc_as_b.symm, ← op_assoc]

private theorem BigCompat.replicate_scaleDiv_aux (h : Heaplet) (n : Nat) :
    ∀ (k : Nat) (hk : 0 < k) (hkn : k ≤ n),
      BigCompat (List.replicate k (h.scaleDiv n (by omega))) ∧
      bigOp (List.replicate k (h.scaleDiv n (by omega))) = h.scaleRatio k n hk hkn
  | 0, hk, _ => False.elim (Nat.lt_irrefl 0 hk)
  | 1, _, h1n => by
    refine ⟨⟨compat_empty_right _, trivial⟩, ?_⟩
    show op (h.scaleDiv n (by omega)) empty = h.scaleRatio 1 n (Nat.succ_pos 0) h1n
    rw [op_empty_right, scaleRatio_one]
  | k + 2, _, hk2n => by
    have hk1 : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨hbc, heq⟩ := BigCompat.replicate_scaleDiv_aux h n (k + 1) hk1 (by omega)
    refine ⟨⟨?_, hbc⟩, ?_⟩
    · show Compat (h.scaleDiv n (by omega)) (bigOp (List.replicate (k + 1) (h.scaleDiv n (by omega))))
      rw [heq]
      exact compat_scaleDiv_scaleRatio h hk1 hk2n
    · show op (h.scaleDiv n (by omega)) (bigOp (List.replicate (k + 1) (h.scaleDiv n (by omega)))) =
        h.scaleRatio (k + 2) n (Nat.succ_pos _) hk2n
      rw [heq]
      exact op_scaleDiv_scaleRatio h hk1 hk2n

/-- Splitting any heaplet `h` into `n > 0` reader shares `h.scaleDiv n hn` is globally
`BigCompat` and composes back to `h.stripDealloc`! -/
theorem BigCompat.replicate_scaleDiv (h : Heaplet) (n : Nat) (hn : 0 < n) :
    BigCompat (List.replicate n (h.scaleDiv n hn)) ∧
    bigOp (List.replicate n (h.scaleDiv n hn)) = h.stripDealloc := by
  obtain ⟨hbc, heq⟩ := BigCompat.replicate_scaleDiv_aux h n n hn (Nat.le_refl n)
  rw [scaleRatio_self] at heq
  exact ⟨hbc, heq⟩

end Heaplet

/-! ## 4. Multi-Thread PCM → C11 DRF Soundness Theorems -/

/-- Pairwise PCM compatibility across a family of thread-owned heaplets. -/
def PairwiseCompat {ι : Type} (H : ι → Heaplet) : Prop :=
  ∀ i j, i ≠ j → Heaplet.Compat (H i) (H j)

/-- Pairwise-compatible thread heaplets covering each thread's step footprint rule out any C11 data race. -/
theorem PairwiseCompat.no_data_race {ι : Type} {p : Prog} {cfg : PointerConfig}
    {pool : ThreadPool ι} {H : ι → Heaplet}
    (hpc : PairwiseCompat H)
    (hcov : ∀ i, (H i).coversFootprint (stepFootprint p cfg ((pool.threads i).resume pool.memory))) :
    ¬ ThreadPool.HasDataRace p cfg pool := by
  rintro ⟨i, j, hne, hrace⟩
  exact Heaplet.compat_covers_no_race (hpc i j hne) (hcov i) (hcov j) hrace

/-- Global `BigCompat` over `Fin n` implies pairwise compatibility and absence of any C11 data race. -/
theorem Heaplet.BigCompat.no_data_race {n : Nat} {p : Prog} {cfg : PointerConfig}
    {pool : ThreadPool (Fin n)} {H : Fin n → Heaplet}
    (hbc : Heaplet.BigCompat (List.ofFn H))
    (hcov : ∀ i, (H i).coversFootprint (stepFootprint p cfg ((pool.threads i).resume pool.memory))) :
    ¬ ThreadPool.HasDataRace p cfg pool := by
  refine PairwiseCompat.no_data_race (H := H) ?_ hcov
  intro i j hne
  have hi : i.val < (List.ofFn H).length := by simp [i.isLt]
  have hj : j.val < (List.ofFn H).length := by simp [j.isLt]
  have hvalNe : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hc := Heaplet.BigCompat.pairwise hbc hi hj hvalNe
  simpa using hc

/-- General PCM → C11 DRF lifting for an arbitrary thread index type `ι`. -/
theorem ThreadPool.pcm_drf_safe {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {start : ThreadPool ι}
    (Inv : ThreadPool ι → (ι → Heaplet) → Prop)
    (hInit : ∃ H0, Inv start H0)
    (hCompat : ∀ pool H, Inv pool H → PairwiseCompat H)
    (hNoUB : ∀ pool H, Inv pool H → ∀ i, pool.threads i ≠ .ub)
    (hCovers : ∀ pool H, Inv pool H →
      ∀ i, (H i).coversFootprint (stepFootprint p cfg ((pool.threads i).resume pool.memory)))
    (hStep : ∀ pool H i out, Inv pool H →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      ∃ H', Inv (pool.afterStep i out) H') :
    ThreadPool.DRFSafe p cfg ext start := by
  refine ThreadPool.drf_of_invariant (I := fun pool => ∃ H, Inv pool H) hInit ?_ ?_
  · intro pool i out ⟨H, hI⟩ hstep
    exact hStep pool H i out hI hstep
  · intro pool ⟨H, hI⟩
    exact ⟨hNoUB pool H hI, PairwiseCompat.no_data_race (hCompat pool H hI) (hCovers pool H hI)⟩

private theorem ofFn_set_eq_update {n : Nat} (H : Fin n → Heaplet) (i : Fin n) (h' : Heaplet) :
    (List.ofFn H).set i.val h' = List.ofFn (fun j => if j = i then h' else H j) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_set, List.length_ofFn] at hk1
    by_cases hki : k = i.val
    · subst hki
      simp [List.getElem_set_self, Fin.eta]
    · rw [List.getElem_set_ne (Ne.symm hki)]
      simp only [List.getElem_ofFn]
      have hne : (⟨k, hk1⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
      simp [hne]

/-- **Compositional Multi-Thread PCM → C11 DRF Soundness Theorem** (with reachable invariant):
each thread `i : Fin n` is verified **in isolation** against an arbitrary opaque PCM frame `Fr`.
Composing all `n` threads with `BigCompat` yields full arbitrary-interleaving C11 DRF
(`ThreadPool.DRFSafe`) AND preserves the global PCM decomposition at every reachable state! -/
theorem ThreadPool.pcm_cohort_drf_safe_with_inv {n : Nat}
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start : ThreadPool (Fin n)} {H0 : Fin n → Heaplet} {F : Heaplet}
    (TInv : Fin n → ThreadControl → Heaplet → Prop)
    (hBig0 : Heaplet.BigCompat (List.ofFn H0))
    (hHolds0 : Heaplet.Holds start.memory (Heaplet.bigOp (List.ofFn H0)) F)
    (hTInv0 : ∀ i, TInv i (start.threads i) (H0 i))
    (hLocal : ∀ (i : Fin n) (t : ThreadControl) (h Fr : Heaplet) (m : Mem),
      TInv i t h →
      Heaplet.Holds m h Fr →
      t ≠ .ub ∧
      h.coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ h', TInv i (.suspend out) h' ∧ Heaplet.Holds (threadMemory out m) h' Fr) :
    ThreadPool.DRFSafe p cfg ext start ∧
    ∀ finish, Star (ThreadPool.Step p cfg ext) start finish →
      ∃ H : Fin n → Heaplet,
        Heaplet.BigCompat (List.ofFn H) ∧
        Heaplet.Holds finish.memory (Heaplet.bigOp (List.ofFn H)) F ∧
        ∀ i, TInv i (finish.threads i) (H i) := by
  let Inv : ThreadPool (Fin n) → Prop := fun pool =>
    ∃ H : Fin n → Heaplet,
      Heaplet.BigCompat (List.ofFn H) ∧
      Heaplet.Holds pool.memory (Heaplet.bigOp (List.ofFn H)) F ∧
      ∀ i, TInv i (pool.threads i) (H i)
  have hPres : ∀ pool i out, Inv pool →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      Inv (pool.afterStep i out) := by
    intro pool i out ⟨H, hBig, hHolds, hTInv⟩ hstep
    have hi : i.val < (List.ofFn H).length := by simp [i.isLt]
    obtain ⟨hcI, heqI⟩ := Heaplet.BigCompat.focus hi hBig
    simp only [List.getElem_ofFn, Fin.eta] at hcI heqI
    rw [← heqI] at hHolds
    have hHoldsI : Heaplet.Holds pool.memory (H i)
        (Heaplet.op (Heaplet.bigOpExcept (List.ofFn H) i.val) F) :=
      hHolds.assoc_in hcI
    have hcExF : Heaplet.Compat (Heaplet.bigOpExcept (List.ofFn H) i.val) F :=
      (Heaplet.compat_op_left hcI hHolds.1).1
    obtain ⟨_, _, hStepI⟩ := hLocal i (pool.threads i) (H i) _ pool.memory (hTInv i) hHoldsI
    obtain ⟨h', hTInv', hHolds'⟩ := hStepI out hstep
    obtain ⟨hHoldsOut, hc'Ex⟩ := hHolds'.assoc_out hcExF
    obtain ⟨hBig', heq'⟩ := Heaplet.BigCompat.replace hi hBig hc'Ex
    rw [ofFn_set_eq_update] at hBig' heq'
    refine ⟨fun j => if j = i then h' else H j, hBig', ?_, ?_⟩
    · show Heaplet.Holds (threadMemory out pool.memory) (Heaplet.bigOp _) F
      rw [heq']; exact hHoldsOut
    · intro j
      by_cases hji : j = i
      · subst hji; simp [ThreadPool.afterStep, hTInv']
      · simp [ThreadPool.afterStep, hji, hTInv j]
  have hSafe : ∀ pool, Inv pool →
      (∀ i, pool.threads i ≠ .ub) ∧ ¬ ThreadPool.HasDataRace p cfg pool := by
    intro pool ⟨H, hBig, hHolds, hTInv⟩
    have hPer : ∀ i, pool.threads i ≠ .ub ∧
        (H i).coversFootprint (stepFootprint p cfg ((pool.threads i).resume pool.memory)) := by
      intro i
      have hi : i.val < (List.ofFn H).length := by simp [i.isLt]
      obtain ⟨hcI, heqI⟩ := Heaplet.BigCompat.focus hi hBig
      simp only [List.getElem_ofFn, Fin.eta] at hcI heqI
      rw [← heqI] at hHolds
      obtain ⟨hnub, hcov, _⟩ := hLocal i (pool.threads i) (H i) _ pool.memory
        (hTInv i) (hHolds.assoc_in hcI)
      exact ⟨hnub, hcov⟩
    exact ⟨fun i => (hPer i).1, Heaplet.BigCompat.no_data_race hBig (fun i => (hPer i).2)⟩
  refine ⟨ThreadPool.drf_of_invariant ⟨H0, hBig0, hHolds0, hTInv0⟩ hPres hSafe, ?_⟩
  intro finish run
  exact ThreadPool.prefix_invariant ⟨H0, hBig0, hHolds0, hTInv0⟩ hPres run

/-- **Compositional Multi-Thread PCM → C11 DRF Soundness Theorem**. -/
theorem ThreadPool.pcm_cohort_drf_safe {n : Nat}
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start : ThreadPool (Fin n)} {H0 : Fin n → Heaplet} {F : Heaplet}
    (TInv : Fin n → ThreadControl → Heaplet → Prop)
    (hBig0 : Heaplet.BigCompat (List.ofFn H0))
    (hHolds0 : Heaplet.Holds start.memory (Heaplet.bigOp (List.ofFn H0)) F)
    (hTInv0 : ∀ i, TInv i (start.threads i) (H0 i))
    (hLocal : ∀ (i : Fin n) (t : ThreadControl) (h Fr : Heaplet) (m : Mem),
      TInv i t h →
      Heaplet.Holds m h Fr →
      t ≠ .ub ∧
      h.coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ h', TInv i (.suspend out) h' ∧ Heaplet.Holds (threadMemory out m) h' Fr) :
    ThreadPool.DRFSafe p cfg ext start :=
  (ThreadPool.pcm_cohort_drf_safe_with_inv TInv hBig0 hHolds0 hTInv0 hLocal).1

private theorem ofFn_const_eq_replicate {n : Nat} (x : Heaplet) :
    List.ofFn (fun _ : Fin n => x) = List.replicate n x := by
  apply List.ext_getElem <;> simp

private theorem ofFn_op_eq_zipWith {n : Nat} (A B : Fin n → Heaplet) :
    List.ofFn (fun i => Heaplet.op (A i) (B i)) = List.zipWith Heaplet.op (List.ofFn A) (List.ofFn B) := by
  apply List.ext_getElem <;> simp

/-- **N Concurrent Readers Sharing an Immutable Table with Disjoint Private Buffers / TLS**:
directly upgrades the `libpsl` `Goal.concurrent_read_safety` pattern to true C11 DRF!

- Splits `hTable` into `n` globally PCM-compatible `1/n` reader shares `hTable.scaleDiv n hn`,
  holding back `hTable.deallocPart` in the outer frame.
- Each thread `i : Fin n` owns its `1/n` read-only share of `hTable` composed with its own
  mutable private heaplet `hPriv` (stack, private output buffer, private TLS `errno`/`strerror`).
- Proves **both** `ThreadPool.DRFSafe` across all interleavings **and** exact full-ownership
  reclamation of `hTable` (including `Frac.full` + `Dealloc`) at every reachable state (e.g.
  after all reader threads join, enabling safe `free` / `psl_free`)! -/
theorem ThreadPool.pcm_shared_readonly_table_drf_safe {n : Nat} (hn : 0 < n)
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start : ThreadPool (Fin n)} {hTable : Heaplet} {hPriv0 : Fin n → Heaplet} {F : Heaplet}
    (RInv : Fin n → ThreadControl → Heaplet → Prop)
    (hBigPriv0 : Heaplet.BigCompat (List.ofFn hPriv0))
    (hCompatTablePriv0 : Heaplet.Compat hTable (Heaplet.bigOp (List.ofFn hPriv0)))
    (hHolds0 : Heaplet.Holds start.memory
      (Heaplet.op hTable (Heaplet.bigOp (List.ofFn hPriv0))) F)
    (hRInv0 : ∀ i, RInv i (start.threads i) (hPriv0 i))
    (hLocal : ∀ (i : Fin n) (t : ThreadControl) (hPriv Fr : Heaplet) (m : Mem),
      RInv i t hPriv →
      Heaplet.Compat (hTable.scaleDiv n hn) hPriv →
      Heaplet.Holds m (Heaplet.op (hTable.scaleDiv n hn) hPriv) Fr →
      t ≠ .ub ∧
      (Heaplet.op (hTable.scaleDiv n hn) hPriv).coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ hPriv',
          RInv i (.suspend out) hPriv' ∧
          Heaplet.Compat (hTable.scaleDiv n hn) hPriv' ∧
          Heaplet.Holds (threadMemory out m) (Heaplet.op (hTable.scaleDiv n hn) hPriv') Fr) :
    ThreadPool.DRFSafe p cfg ext start ∧
    ∀ finish, Star (ThreadPool.Step p cfg ext) start finish →
      ∃ hPrivF : Fin n → Heaplet,
        Heaplet.BigCompat (List.ofFn hPrivF) ∧
        Heaplet.Compat hTable (Heaplet.bigOp (List.ofFn hPrivF)) ∧
        Heaplet.Holds finish.memory
          (Heaplet.op hTable (Heaplet.bigOp (List.ofFn hPrivF))) F ∧
        ∀ i, RInv i (finish.threads i) (hPrivF i) := by
  let hSh := hTable.scaleDiv n hn
  let hDe := hTable.deallocPart
  let hSt := hTable.stripDealloc
  have hDeSt_c : Heaplet.Compat hDe hSt := Heaplet.compat_deallocPart_stripDealloc hTable
  have hDeSt_op : Heaplet.op hDe hSt = hTable := Heaplet.op_deallocPart_stripDealloc hTable
  obtain ⟨hBigSh, hOpSh⟩ := Heaplet.BigCompat.replicate_scaleDiv hTable n hn
  rw [← ofFn_const_eq_replicate] at hBigSh hOpSh
  -- Reassociate `Holds start.memory (op (op hDe hSt) (bigOp hPriv0)) F` into
  -- `Holds start.memory (op hSt (bigOp hPriv0)) (op hDe F)`.
  rw [← hDeSt_op] at hCompatTablePriv0 hHolds0
  have ⟨hcStPriv0, hcDe_StPriv0⟩ := Heaplet.compat_op_left hDeSt_c hCompatTablePriv0
  have hHoldsShPriv0 : Heaplet.Holds start.memory
      (Heaplet.op hSt (Heaplet.bigOp (List.ofFn hPriv0))) (Heaplet.op hDe F) := by
    rw [Heaplet.op_assoc] at hHolds0
    have hcomm : Heaplet.Holds start.memory
        (Heaplet.op (Heaplet.op hSt (Heaplet.bigOp (List.ofFn hPriv0))) hDe) F := by
      rw [Heaplet.op_comm hcDe_StPriv0.symm]
      exact hHolds0
    exact hcomm.assoc_in hcDe_StPriv0.symm
  let H0 : Fin n → Heaplet := fun i => Heaplet.op hSh (hPriv0 i)
  have hZip0 : Heaplet.BigCompat (List.ofFn H0) ∧
      Heaplet.bigOp (List.ofFn H0) = Heaplet.op hSt (Heaplet.bigOp (List.ofFn hPriv0)) := by
    dsimp only [H0, hSt, hSh]
    rw [ofFn_op_eq_zipWith, ← hOpSh]
    exact Heaplet.BigCompat.zipWith_op (by simp) hBigSh hBigPriv0 (by rw [hOpSh]; exact hcStPriv0)
  have hShPriv0_c : ∀ i, Heaplet.Compat hSh (hPriv0 i) := by
    intro i
    have hi1 : i.val < (List.ofFn (fun _ : Fin n => hSh)).length := by simp [i.isLt]
    have h1 : Heaplet.Compat hSh (Heaplet.bigOp (List.ofFn hPriv0)) := by
      have hc := Heaplet.BigCompat.compat_of_compat_bigOp hBigSh
        (by rw [hOpSh]; exact hcStPriv0.symm) hi1
      simpa using hc.symm
    have hi2 : i.val < (List.ofFn hPriv0).length := by simp [i.isLt]
    have hc2 := Heaplet.BigCompat.compat_of_compat_bigOp hBigPriv0 h1 hi2
    simpa using hc2
  let TInv : Fin n → ThreadControl → Heaplet → Prop := fun i t h =>
    ∃ hPriv, h = Heaplet.op hSh hPriv ∧ Heaplet.Compat hSh hPriv ∧ RInv i t hPriv
  have hLocalT : ∀ (i : Fin n) (t : ThreadControl) (h Fr : Heaplet) (m : Mem),
      TInv i t h →
      Heaplet.Holds m h Fr →
      t ≠ .ub ∧
      h.coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ h', TInv i (.suspend out) h' ∧ Heaplet.Holds (threadMemory out m) h' Fr := by
    rintro i t h Fr m ⟨hPriv, rfl, hcShPr, hR⟩ hHolds
    obtain ⟨hnub, hcov, hstep⟩ := hLocal i t hPriv Fr m hR hcShPr hHolds
    refine ⟨hnub, hcov, fun out hs => ?_⟩
    obtain ⟨hPriv', hR', hcShPr', hHolds'⟩ := hstep out hs
    exact ⟨Heaplet.op hSh hPriv', ⟨hPriv', rfl, hcShPr', hR'⟩, hHolds'⟩
  obtain ⟨hdrf, hReach⟩ := ThreadPool.pcm_cohort_drf_safe_with_inv (H0 := H0)
      (F := Heaplet.op hDe F) TInv hZip0.1 (by rw [hZip0.2]; exact hHoldsShPriv0)
      (fun i => ⟨hPriv0 i, rfl, hShPriv0_c i, hRInv0 i⟩) hLocalT
  refine ⟨hdrf, ?_⟩
  intro finish run
  obtain ⟨HF, hBigF, hHoldsF, hTInvF⟩ := hReach finish run
  let hPrivF : Fin n → Heaplet := fun i => Classical.choose (hTInvF i)
  have hSpecF : ∀ i, HF i = Heaplet.op hSh (hPrivF i) ∧
      Heaplet.Compat hSh (hPrivF i) ∧ RInv i (finish.threads i) (hPrivF i) :=
    fun i => Classical.choose_spec (hTInvF i)
  have hEqF : ∀ i, HF i = Heaplet.op hSh (hPrivF i) := fun i => (hSpecF i).1
  have hCompatShF : ∀ i, Heaplet.Compat hSh (hPrivF i) := fun i => (hSpecF i).2.1
  have hRInvF : ∀ i, RInv i (finish.threads i) (hPrivF i) := fun i => (hSpecF i).2.2
  have hSplitOp : ∀ (l : List (Fin n)),
      Heaplet.BigCompat (l.map HF) →
      Heaplet.BigCompat (l.map (fun _ => hSh)) ∧
      Heaplet.BigCompat (l.map hPrivF) ∧
      Heaplet.Compat (Heaplet.bigOp (l.map (fun _ => hSh))) (Heaplet.bigOp (l.map hPrivF)) ∧
      Heaplet.bigOp (l.map HF) =
        Heaplet.op (Heaplet.bigOp (l.map (fun _ => hSh))) (Heaplet.bigOp (l.map hPrivF)) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨trivial, trivial, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm⟩
    | cons hd tl ih =>
      rintro ⟨hcHd, hbcTl⟩
      obtain ⟨hbcShTl, hbcPrTl, hcShPrTl, heqTl⟩ := ih hbcTl
      rw [hEqF hd, heqTl] at hcHd
      have hcHd_shPr : Heaplet.Compat hSh (hPrivF hd) := hCompatShF hd
      obtain ⟨hcShHd_rest, hcPrHd_rest⟩ := Heaplet.compat_op_mono_left hcHd_shPr hcHd
      obtain ⟨hcShHd_shTl, _⟩ := Heaplet.compat_op_right hcShPrTl hcShHd_rest
      obtain ⟨hcPrHd_shTl, hcPrHdShTl_prTl⟩ := Heaplet.compat_op_right hcShPrTl hcPrHd_rest
      have hcPrHd_prTl : Heaplet.Compat (hPrivF hd) (Heaplet.bigOp (tl.map hPrivF)) :=
        (Heaplet.compat_op_mono_left hcPrHd_shTl hcPrHdShTl_prTl).1
      have hcRest : Heaplet.Compat (Heaplet.op (Heaplet.op hSh (hPrivF hd)) (Heaplet.bigOp (tl.map fun _ => hSh)))
          (Heaplet.bigOp (tl.map hPrivF)) := (Heaplet.compat_op_right hcShPrTl hcHd).2
      have hcLeft : Heaplet.Compat (Heaplet.op hSh (hPrivF hd)) (Heaplet.bigOp (tl.map fun _ => hSh)) :=
        (Heaplet.compat_op_right hcShPrTl hcHd).1
      have hre1 : Heaplet.op (Heaplet.op hSh (hPrivF hd)) (Heaplet.bigOp (tl.map fun _ => hSh)) =
          Heaplet.op (Heaplet.op hSh (Heaplet.bigOp (tl.map fun _ => hSh))) (hPrivF hd) := by
        rw [Heaplet.op_assoc, Heaplet.op_comm hcPrHd_shTl, ← Heaplet.op_assoc]
      have hcShAll_prHd : Heaplet.Compat (Heaplet.op hSh (Heaplet.bigOp (tl.map fun _ => hSh))) (hPrivF hd) := by
        have hc1 := (Heaplet.compat_op_left hcHd_shPr hcLeft).2
        rw [Heaplet.op_comm hcPrHd_shTl] at hc1
        exact (Heaplet.compat_op_right hcPrHd_shTl.symm hc1).2
      rw [hre1] at hcRest
      have hcAll : Heaplet.Compat (Heaplet.op hSh (Heaplet.bigOp (tl.map fun _ => hSh)))
          (Heaplet.op (hPrivF hd) (Heaplet.bigOp (tl.map hPrivF))) :=
        (Heaplet.compat_op_left hcShAll_prHd hcRest).2
      refine ⟨⟨hcShHd_shTl, hbcShTl⟩, ⟨hcPrHd_prTl, hbcPrTl⟩, hcAll, ?_⟩
      show Heaplet.op (HF hd) (Heaplet.bigOp (tl.map HF)) =
        Heaplet.op (Heaplet.op hSh (Heaplet.bigOp (tl.map fun _ => hSh)))
          (Heaplet.op (hPrivF hd) (Heaplet.bigOp (tl.map hPrivF)))
      rw [hEqF hd, heqTl, Heaplet.op_assoc, Heaplet.op_left_comm hcPrHd_shTl, ← Heaplet.op_assoc]
  have hMapOfFn : ∀ (f : Fin n → Heaplet), (List.finRange n).map f = List.ofFn f := by
    intro f
    apply List.ext_getElem <;> simp
  rw [← hMapOfFn HF] at hBigF hHoldsF
  obtain ⟨_, hBigPrivF, hcShAllPrivF, heqF⟩ := hSplitOp (List.finRange n) hBigF
  simp only [hMapOfFn] at hBigPrivF hcShAllPrivF heqF
  dsimp only [hSh] at hcShAllPrivF heqF
  rw [hOpSh] at hcShAllPrivF heqF
  rw [hMapOfFn, heqF] at hHoldsF
  have hcDeF : Heaplet.Compat hDe F := by
    have hcomm : Heaplet.Compat (Heaplet.op (Heaplet.op hSt (Heaplet.bigOp (List.ofFn hPriv0))) hDe) F := by
      rw [Heaplet.op_comm hcDe_StPriv0.symm, ← Heaplet.op_assoc]; exact hHolds0.1
    exact (Heaplet.compat_op_left hcDe_StPriv0.symm hcomm).1
  obtain ⟨hHoldsComb, hcStPriv_De⟩ := hHoldsF.assoc_out hcDeF
  have hcDe_StPrivF : Heaplet.Compat hDe (Heaplet.op hSt (Heaplet.bigOp (List.ofFn hPrivF))) :=
    hcStPriv_De.symm
  have ⟨_, hcDeSt_PrivF⟩ := Heaplet.compat_op_right hcShAllPrivF hcDe_StPrivF
  rw [hDeSt_op] at hcDeSt_PrivF
  have hHoldsFinal : Heaplet.Holds finish.memory
      (Heaplet.op hTable (Heaplet.bigOp (List.ofFn hPrivF))) F := by
    rw [Heaplet.op_comm hcStPriv_De, ← Heaplet.op_assoc, hDeSt_op] at hHoldsComb
    exact hHoldsComb
  exact ⟨hPrivF, hBigPrivF, hcDeSt_PrivF, hHoldsFinal, hRInvF⟩

end SepLogic.PCM
