import VCGen.Core

/-!
# Local Buffer, Watermark, Footprint, and Stack-Slot Abstractions (`C99.Proof.LocalBuf`)

Minimal, 100% zlib-agnostic abstractions driven by pointer-chasing buffer proofs:
- `ROByteBuf`: read-only concrete byte range inside a block.
- `CursorBuf`: monotone watermark read/write byte buffer (`[beg, cur)` concrete, `[cur, cap)` writable).
- `MemMutRange`: exact single-block byte-range mutation footprint.
- `StackU64Slot`: 8-byte aligned `.stack` slot for address-taken `u64` locals.
- Small VCGen helpers (`vcBinary_ptr_sub_int`, `vcBinary_ptr_ptr_lt`, `coerceCallArgs_memcpy`,
  `SpecEnv.empty`, `SpecEnv.insert`).
-/

namespace VCGen

open C99 Machine C99.Sem C99.Proof

/-! ## 1. Read-Only Concrete Byte Buffer (`ROByteBuf`) -/

/-- Bytes `[lo, hi)` in block `b` exist and are concrete `.byte u`. -/
def ROByteBuf (m : Mem) (b : BlockId) (lo hi : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ lo ≤ hi ∧ hi ≤ blk.size ∧
    ∀ i, lo ≤ i → i < hi → ∃ u : UInt8, blk.bytes i = .byte u

theorem ROByteBuf.lt_nextBlock {m : Mem} {b : BlockId} {lo hi : Nat}
    (h : ROByteBuf m b lo hi) : b < m.nextBlock := by
  rcases h with ⟨blk, hb, _⟩
  exact lt_nextBlock_of_some hb

theorem ROByteBuf.blocks_eq {m1 m2 : Mem} {b : BlockId} {lo hi : Nat}
    (h : ROByteBuf m1 b lo hi) (heq : m2.blocks b = m1.blocks b) : ROByteBuf m2 b lo hi := by
  rcases h with ⟨blk, hb, h1, h2, h3⟩
  exact ⟨blk, heq ▸ hb, h1, h2, h3⟩

theorem ROByteBuf.of_regSlotExt {m_clean m : Mem} {bs : List BlockId}
    {b : BlockId} {lo hi : Nat}
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (h : ROByteBuf m_clean b lo hi) : ROByteBuf m b lo hi := by
  rcases h with ⟨blk, hb, h1, h2, h3⟩
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
  exact ⟨blk, (hagree b hnb).trans hb, h1, h2, h3⟩

theorem ROByteBuf.readBytes {m : Mem} {b : BlockId} {off : Int64} {lo hi pos n : Nat}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos + n ≤ hi) :
    ∃ bs, m.readBytes b off n = some bs ∧ bs.length = n ∧
      ∀ x ∈ bs, ∃ u : UInt8, x = .byte u := by
  rcases h with ⟨blk, hb, _, hsz, hconcr⟩
  have hin : Mem.inBounds blk off n = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hoff]; exact Nat.le_trans (by omega) hsz⟩
  refine ⟨_, readBytes_of_bounds hb hin, by simp, ?_⟩
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨i, hi_mem, rfl⟩
  have hi_lt : i < n := List.mem_range.mp hi_mem
  have hnat : off.toInt.toNat = pos := by omega
  rw [hnat]
  exact hconcr (pos + i) (by omega) (by omega)

theorem ROByteBuf.readByte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {lo hi pos : Nat} {el : CTy}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos < hi) (hel : el.unqual = .int .u8) :
    ∃ u : UInt8, Sem.readVal tags m b off el = some (.int .u8 u.toBitVec) := by
  rcases h with ⟨blk, hb, _, hsz, hconcr⟩
  obtain ⟨u, hu⟩ := hconcr pos hlo hhi
  have h0 : 0 ≤ off.toInt := by omega
  have hal : Mem.isAligned blk off 1 = true := isAligned_one h0
  have hin : Mem.inBounds blk off 1 = true :=
    inBounds_iff.mpr ⟨h0, by rw [hoff]; exact Nat.le_trans (by omega) hsz⟩
  have hrd : m.readBytes b off 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin]
    have hnat : off.toInt.toNat = pos := by omega
    simp [hnat, hu]
  refine ⟨u, ?_⟩
  unfold Sem.readVal
  rw [← cty_unqual_idem el, hel]
  change (do let blk ← m.blocks b
             let _ ← guard (Mem.isAligned blk off 1 = true)
             let bs ← m.readBytes b off 1
             let v ← Mem.decodeInt .u8 bs
             pure (Val.int .u8 v)) = _
  simp only [hb, hal, guard_true, hrd, decodeInt_u8_byte, bind, Option.bind, pure, Pure.pure]

theorem ROByteBuf.evalPtrAdd_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {lo hi pos : Nat} {el : CTy} {k : Nat}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int))
    (hle : pos + k ≤ hi) (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el k =
      some (.ptr b (Int64.ofInt (off.toInt + k))) := by
  rcases h with ⟨blk, hb, _, hsz, _⟩
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  by_cases hkz : (k : Int) == 0 && cfg.allowAddZeroAny
  · have hk0 : k = 0 := by simp at hkz; exact hkz.1
    subst hk0
    have ha : cfg.allowAddZeroAny = true := by simpa using hkz
    simp [Sem.evalPtrAdd, ha]
  · have hkz_f : ((k : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz_ty, bind, Option.bind, guard, Pure.pure]
    rw [Int.ofNat_one, show max (1 : Int) 1 = 1 from rfl, Int.mul_one]
    have hg : 0 ≤ off.toInt + (k : Int) ∧ off.toInt + (k : Int) ≤ (blk.size : Int) := by omega
    simp [hg]

theorem ROByteBuf.evalPtrSub_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {lo hi pos k : Nat} {el : CTy}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int))
    (hk : k ≤ pos) (hpos : pos ≤ hi) (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el (-(k : Int)) =
      some (.ptr b (Int64.ofInt (off.toInt - k))) := by
  rcases h with ⟨blk, hb, _, hsz, _⟩
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  by_cases hkz : k = 0
  · subst hkz
    have hadd0 : Sem.evalPtrAdd cfg tags m (.ptr b off) el 0 = some (.ptr b off) := by
      unfold Sem.evalPtrAdd
      by_cases hallow : cfg.allowAddZeroAny = true
      · simp [hallow]
      · simp [hallow, hb, hsz_ty, show (0 : Int) ≤ off.toInt by omega,
          show off.toInt ≤ (blk.size : Int) by omega, Int64.ofInt_toInt]
    simpa [Int.sub_zero, Int64.ofInt_toInt] using hadd0
  · have hne : (-(k : Int) == 0 && cfg.allowAddZeroAny) = false := by
      simp [Int.neg_eq_zero, hkz]
    unfold Sem.evalPtrAdd
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hb, hsz_ty, bind, Option.bind]
    rw [Int.ofNat_one, show max (1 : Int) 1 = 1 from rfl, Int.mul_one, Int.add_neg_eq_sub]
    have h1 : (k : Int) ≤ off.toInt := by omega
    have h2 : off.toInt - (k : Int) ≤ (blk.size : Int) := by omega
    simp [guard, Pure.pure, h1, h2]

theorem ROByteBuf.evalPtrCmp_lt {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {lo hi p1 p2 : Nat}
    (h : ROByteBuf m b lo hi) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ hi) (hp2 : p2 ≤ hi) :
    Sem.evalPtrCmp m .lt (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if decide (p1 < p2) then 1 else 0)) := by
  rcases h with ⟨blk, hb, _, hsz, _⟩
  unfold Sem.evalPtrCmp
  have h1 : (0 : Int) ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by omega
  have hcmp : Sem.cmpOrd .lt o1.toInt o2.toInt = decide (p1 < p2) := by
    simp [Sem.cmpOrd, ho1, ho2]
  simp [hb, h1.1, h1.2, h2.1, h2.2, hcmp]

theorem ROByteBuf.evalPtrCmp_le {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {lo hi p1 p2 : Nat}
    (h : ROByteBuf m b lo hi) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ hi) (hp2 : p2 ≤ hi) :
    Sem.evalPtrCmp m .le (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if decide (p1 ≤ p2) then 1 else 0)) := by
  rcases h with ⟨blk, hb, _, hsz, _⟩
  unfold Sem.evalPtrCmp
  have h1 : (0 : Int) ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by omega
  have hcmp : Sem.cmpOrd .le o1.toInt o2.toInt = decide (p1 ≤ p2) := by
    simp [Sem.cmpOrd, ho1, ho2]
  simp [hb, h1.1, h1.2, h2.1, h2.2, hcmp]

theorem ROByteBuf.evalPtrDiff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {o1 o2 : Int64} {lo hi p1 p2 : Nat} {el : CTy}
    (h : ROByteBuf m b lo hi) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ hi) (hp2 : p2 ≤ hi) (hel : el.unqual = .int .u8) :
    Sem.evalPtrDiff cfg tags m (.ptr b o1) (.ptr b o2) el =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((p1 : Int) - (p2 : Int)))) := by
  rcases h with ⟨blk, hb, _, hsz, _⟩
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : (max 1 (sizeofTy tags el) : Int) = 1 := by rw [hsz_ty]; rfl
  have hbound : IntKind.i64.inRange ((p1 : Int) - (p2 : Int)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, ho1, ho2, hmax]
  have h1 : (0 : Int) ≤ (p1 : Int) ∧ (p1 : Int) ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ (p2 : Int) ∧ (p2 : Int) ≤ (blk.size : Int) := by omega
  simp only [h1.1, h1.2, h2.1, h2.2, decide_true, Bool.and_self, guard_true, Int.emod_one,
    beq_self_eq_true, Int.ediv_one]
  unfold Sem.ofIntExact
  simp only [hbound, ↓reduceIte, IntKind.signed]

theorem ROByteBuf.of_roExt {m1 m2 : Mem} {b : BlockId} {lo hi : Nat}
    (h : ROByteBuf m1 b lo hi) (hro : ROExt m1 m2) : ROByteBuf m2 b lo hi :=
  h.blocks_eq (hro.2.1 b h.lt_nextBlock)

theorem ROByteBuf.of_freeStack_ne {m : Mem} {bids : List BlockId} {b : BlockId}
    {lo hi : Nat} (h : ROByteBuf m b lo hi) (hnot : b ∉ bids) :
    ROByteBuf (m.freeStack bids) b lo hi :=
  h.blocks_eq (freeStack_blocks_not_mem m bids hnot)

theorem ROByteBuf.of_dropBlks_ne {m : Mem} {bs : List BlockId} {b : BlockId}
    {lo hi : Nat} (h : ROByteBuf m b lo hi) (hnot : b ∉ bs) :
    ROByteBuf (dropBlks m bs) b lo hi :=
  h.blocks_eq (dropBlks_blocks_not_mem m bs hnot)

/-! ## 2. Monotone Watermark Read/Write Buffer (`CursorBuf`) -/

/-- Monotone watermark buffer on `.rw` block `b`:
`[beg, cur)` are concrete `.byte u` bytes; `[cur, cap)` is a writable suffix. -/
def CursorBuf (m : Mem) (b : BlockId) (beg cur cap : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧
    beg ≤ cur ∧ cur ≤ cap ∧ cap ≤ blk.size ∧
    ∀ i, beg ≤ i → i < cur → ∃ u : UInt8, blk.bytes i = .byte u

theorem CursorBuf.lt_nextBlock {m : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m b beg cur cap) : b < m.nextBlock := by
  rcases h with ⟨blk, hb, _⟩
  exact lt_nextBlock_of_some hb

theorem CursorBuf.blocks_eq {m1 m2 : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m1 b beg cur cap) (heq : m2.blocks b = m1.blocks b) :
    CursorBuf m2 b beg cur cap := by
  rcases h with ⟨blk, hb, hperm, h1, h2, h3, h4⟩
  exact ⟨blk, heq ▸ hb, hperm, h1, h2, h3, h4⟩

theorem CursorBuf.of_regSlotExt {m_clean m : Mem} {bs : List BlockId}
    {b : BlockId} {beg cur cap : Nat}
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (h : CursorBuf m_clean b beg cur cap) : CursorBuf m b beg cur cap := by
  rcases h with ⟨blk, hb, hperm, h1, h2, h3, h4⟩
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
  exact ⟨blk, (hagree b hnb).trans hb, hperm, h1, h2, h3, h4⟩

theorem CursorBuf.freeStack_ne {m : Mem} {bids : List BlockId} {b : BlockId}
    {beg cur cap : Nat} (h : CursorBuf m b beg cur cap) (hnot : b ∉ bids) :
    CursorBuf (m.freeStack bids) b beg cur cap :=
  CursorBuf.blocks_eq h (freeStack_blocks_not_mem m bids hnot)

theorem CursorBuf.shrink_cur {m : Mem} {b : BlockId} {beg cur' cur cap : Nat}
    (h : CursorBuf m b beg cur cap) (hle1 : beg ≤ cur') (hle2 : cur' ≤ cur) :
    CursorBuf m b beg cur' cap := by
  rcases h with ⟨blk, hb, hperm, _, hcc, hcs, hbytes⟩
  exact ⟨blk, hb, hperm, hle1, Nat.le_trans hle2 hcc, hcs, fun i hi1 hi2 => hbytes i hi1 (by omega)⟩

theorem CursorBuf.validWritableRange {m : Mem} {b : BlockId} {off : Int64}
    {beg cur cap pos n : Nat}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (pos : Int))
    (hle : pos + n ≤ cap) : Libc.validWritableRange m b off n = true := by
  rcases h with ⟨blk, hb, hperm, _, _, hcs, _⟩
  exact validWritableRange_iff.mpr
    ⟨blk, hb, hperm, inBounds_iff.mpr ⟨by omega, by rw [hoff]; exact Nat.le_trans (by omega) hcs⟩⟩

theorem CursorBuf.readByte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {beg cur cap pos : Nat} {el : CTy}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (pos : Int))
    (hlo : beg ≤ pos) (hhi : pos < cur) (hel : el.unqual = .int .u8) :
    ∃ u : UInt8, Sem.readVal tags m b off el = some (.int .u8 u.toBitVec) := by
  rcases h with ⟨blk, hb, _, _, hcc, hcs, hbytes⟩
  obtain ⟨u, hu⟩ := hbytes pos hlo hhi
  have h0 : 0 ≤ off.toInt := by omega
  have hal : Mem.isAligned blk off 1 = true := isAligned_one h0
  have hin : Mem.inBounds blk off 1 = true :=
    inBounds_iff.mpr ⟨h0, by rw [hoff]; exact Nat.le_trans (by omega) hcs⟩
  have hrd : m.readBytes b off 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin]
    have hnat : off.toInt.toNat = pos := by omega
    simp [hnat, hu]
  refine ⟨u, ?_⟩
  unfold Sem.readVal
  rw [← cty_unqual_idem el, hel]
  change (do let blk ← m.blocks b
             let _ ← guard (Mem.isAligned blk off 1 = true)
             let bs ← m.readBytes b off 1
             let v ← Mem.decodeInt .u8 bs
             pure (Val.int .u8 v)) = _
  simp only [hb, hal, guard_true, hrd, decodeInt_u8_byte, bind, Option.bind, pure, Pure.pure]

theorem CursorBuf.readBytes_partial {m : Mem} {b : BlockId} {off : Int64}
    {beg cur cap pos n : Nat}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (pos : Int))
    (hle : pos + n ≤ cap) :
    ∃ bs, m.readBytes b off n = some bs ∧ bs.length = n ∧
      ∀ j < n, beg ≤ pos + j → pos + j < cur → ∃ u : UInt8, bs[j]? = some (.byte u) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, hbytes⟩
  have hin : Mem.inBounds blk off n = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hoff]; exact Nat.le_trans (by omega) hcs⟩
  refine ⟨_, readBytes_of_bounds hb hin, by simp, ?_⟩
  intro j hj hlo hhi
  have hnat : off.toInt.toNat = pos := by omega
  rw [List.getElem?_map, List.getElem?_range hj]
  dsimp only [Option.map]
  rw [hnat]
  obtain ⟨u, hu⟩ := hbytes (pos + j) hlo hhi
  exact ⟨u, by rw [hu]⟩

theorem CursorBuf.write_advance {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bs : List MemByte} {beg cur cap k : Nat}
    (h : CursorBuf m b beg cur cap)
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hwa : BlockWrittenAt blk blk' off bs)
    (hoff : off.toInt = (cur : Int)) (hlen : cur + bs.length ≤ cap) (hk : k ≤ bs.length)
    (hconcr : ∀ j < k, ∃ u : UInt8, bs[j]? = some (.byte u)) :
    CursorBuf m' b beg (cur + k) cap := by
  rcases h with ⟨blk0, hb0, hperm, hbc, hcc, hcs, hbytes⟩
  rw [hb] at hb0
  cases hb0
  refine ⟨blk', hb', hwa.1.2.2.1.symm ▸ hperm, by omega, by omega, hwa.1.1.symm ▸ hcs, ?_⟩
  intro i hi1 hi2
  have hnat : off.toInt.toNat = cur := by omega
  have hbi := hwa.2 i
  rw [hnat] at hbi
  by_cases hlt : i < cur
  · have hcond : ¬ (cur ≤ i ∧ i < cur + bs.length) := by omega
    simp only [hcond, ite_false] at hbi
    rw [hbi]
    exact hbytes i hi1 hlt
  · have hj : i - cur < k := by omega
    have hcond : cur ≤ i ∧ i < cur + bs.length := by omega
    simp only [hcond, and_self, ↓reduceIte] at hbi
    obtain ⟨u, hu⟩ := hconcr (i - cur) hj
    rw [hbi, hu]
    exact ⟨u, rfl⟩

theorem CursorBuf.evalPtrAdd_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {beg cur cap pos : Nat} {el : CTy} {k : Nat}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (pos : Int))
    (hle : pos + k ≤ cap) (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el k =
      some (.ptr b (Int64.ofInt (off.toInt + k))) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  have hsz : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  by_cases hkz : (k : Int) == 0 && cfg.allowAddZeroAny
  · have hk0 : k = 0 := by simp at hkz; exact hkz.1
    subst hk0
    have ha : cfg.allowAddZeroAny = true := by simpa using hkz
    simp [Sem.evalPtrAdd, ha]
  · have hkz_f : ((k : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind, guard, Pure.pure]
    rw [Int.ofNat_one, show max (1 : Int) 1 = 1 from rfl, Int.mul_one]
    have hg : 0 ≤ off.toInt + (k : Int) ∧ off.toInt + (k : Int) ≤ (blk.size : Int) := by omega
    simp [hg]

theorem CursorBuf.evalPtrSub_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {beg cur cap pos k : Nat} {el : CTy}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (pos : Int))
    (hk : k ≤ pos) (hpos : pos ≤ cap) (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el (-(k : Int)) =
      some (.ptr b (Int64.ofInt (off.toInt - k))) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  have hsz : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  by_cases hkz : k = 0
  · subst hkz
    have hadd0 : Sem.evalPtrAdd cfg tags m (.ptr b off) el 0 = some (.ptr b off) := by
      unfold Sem.evalPtrAdd
      by_cases hallow : cfg.allowAddZeroAny = true
      · simp [hallow]
      · simp [hallow, hb, hsz, show (0 : Int) ≤ off.toInt by omega,
          show off.toInt ≤ (blk.size : Int) by omega, Int64.ofInt_toInt]
    simpa [Int.sub_zero, Int64.ofInt_toInt] using hadd0
  · have hne : (-(k : Int) == 0 && cfg.allowAddZeroAny) = false := by
      simp [Int.neg_eq_zero, hkz]
    unfold Sem.evalPtrAdd
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind]
    rw [Int.ofNat_one, show max (1 : Int) 1 = 1 from rfl, Int.mul_one, Int.add_neg_eq_sub]
    have h1 : (k : Int) ≤ off.toInt := by omega
    have h2 : off.toInt - (k : Int) ≤ (blk.size : Int) := by omega
    simp [guard, Pure.pure, h1, h2]

theorem CursorBuf.evalPtrCmp_lt {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {beg cur cap p1 p2 : Nat}
    (h : CursorBuf m b beg cur cap) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ cap) (hp2 : p2 ≤ cap) :
    Sem.evalPtrCmp m .lt (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if decide (p1 < p2) then 1 else 0)) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  unfold Sem.evalPtrCmp
  have h1 : (0 : Int) ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by omega
  have hcmp : Sem.cmpOrd .lt o1.toInt o2.toInt = decide (p1 < p2) := by
    simp [Sem.cmpOrd, ho1, ho2]
  simp [hb, h1.1, h1.2, h2.1, h2.2, hcmp]

theorem CursorBuf.evalPtrCmp_le {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {beg cur cap p1 p2 : Nat}
    (h : CursorBuf m b beg cur cap) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ cap) (hp2 : p2 ≤ cap) :
    Sem.evalPtrCmp m .le (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if decide (p1 ≤ p2) then 1 else 0)) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  unfold Sem.evalPtrCmp
  have h1 : (0 : Int) ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by omega
  have hcmp : Sem.cmpOrd .le o1.toInt o2.toInt = decide (p1 ≤ p2) := by
    simp [Sem.cmpOrd, ho1, ho2]
  simp [hb, h1.1, h1.2, h2.1, h2.2, hcmp]

theorem CursorBuf.evalPtrCmp_ge {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {beg cur cap p1 p2 : Nat}
    (h : CursorBuf m b beg cur cap) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ cap) (hp2 : p2 ≤ cap) :
    Sem.evalPtrCmp m .ge (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if decide (p2 ≤ p1) then 1 else 0)) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  unfold Sem.evalPtrCmp
  have h1 : (0 : Int) ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by omega
  have hcmp : Sem.cmpOrd .ge o1.toInt o2.toInt = decide (p2 ≤ p1) := by
    simp [Sem.cmpOrd, ho1, ho2]
  simp [hb, h1.1, h1.2, h2.1, h2.2, hcmp]

theorem CursorBuf.evalPtrDiff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {o1 o2 : Int64} {beg cur cap p1 p2 : Nat} {el : CTy}
    (h : CursorBuf m b beg cur cap) (ho1 : o1.toInt = (p1 : Int)) (ho2 : o2.toInt = (p2 : Int))
    (hp1 : p1 ≤ cap) (hp2 : p2 ≤ cap) (hel : el.unqual = .int .u8) :
    Sem.evalPtrDiff cfg tags m (.ptr b o1) (.ptr b o2) el =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((p1 : Int) - (p2 : Int)))) := by
  rcases h with ⟨blk, hb, _, _, _, hcs, _⟩
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : (max 1 (sizeofTy tags el) : Int) = 1 := by rw [hsz_ty]; rfl
  have hbound : IntKind.i64.inRange ((p1 : Int) - (p2 : Int)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, ho1, ho2, hmax]
  have h1 : (0 : Int) ≤ (p1 : Int) ∧ (p1 : Int) ≤ (blk.size : Int) := by omega
  have h2 : (0 : Int) ≤ (p2 : Int) ∧ (p2 : Int) ≤ (blk.size : Int) := by omega
  simp only [h1.1, h1.2, h2.1, h2.2, decide_true, Bool.and_self, guard_true, Int.emod_one,
    beq_self_eq_true, Int.ediv_one]
  unfold Sem.ofIntExact
  simp only [hbound, ↓reduceIte, IntKind.signed]

theorem CursorBuf.of_roExt {m1 m2 : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m1 b beg cur cap) (hro : ROExt m1 m2) :
    CursorBuf m2 b beg cur cap :=
  h.blocks_eq (hro.2.1 b h.lt_nextBlock)

theorem CursorBuf.of_dropBlks_ne {m : Mem} {bs : List BlockId} {b : BlockId}
    {beg cur cap : Nat} (h : CursorBuf m b beg cur cap) (hnot : b ∉ bs) :
    CursorBuf (dropBlks m bs) b beg cur cap :=
  h.blocks_eq (dropBlks_blocks_not_mem m bs hnot)

theorem CursorBuf.to_roByteBuf {m : Mem} {b : BlockId} {beg cur cap : Nat}
    (h : CursorBuf m b beg cur cap) : ROByteBuf m b beg cur := by
  rcases h with ⟨blk, hb, _, hbc, hcc, hcs, hbytes⟩
  exact ⟨blk, hb, hbc, Nat.le_trans hcc hcs, hbytes⟩

/-! ## 3. Local Memory Footprint (`MemMutRange`) & Stack Cleanup -/

/-- Only block `b` in byte range `[lo, hi)` may be mutated (plus RO string-literal allocations). -/
def MemMutRange (m m' : Mem) (b : BlockId) (lo hi : Nat) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
  (∀ blk, m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i)

/-! Integer stores have an exact byte-range footprint. -/
theorem writeVal_int_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {k : IntKind}
    {v : BitVec k.bits} (hb : m.blocks b = some blk)
    (hwr : Sem.writeVal m b off (.int k) (.int k v) = some m') :
    m.writeBytes b off (Mem.encodeInt k v) = some m' := by
  unfold Sem.writeVal at hwr
  simp only [CTy.isConst, hb, CTy.unqual, CTy.intKind?, valAsInt?, bind, Option.bind,
    guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned blk off k.align = true := by
    cases hg : Mem.isAligned blk off k.align
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  have heq : BitVec.ofInt k.bits (if k.signed then v.toInt else (v.toNat : Int)) = v := by
    by_cases hs : k.signed <;> simp [hs]
  simpa [heq] using hwr

theorem memMutRange_of_writeVal_int {m m' : Mem} {b : BlockId} {off : Int64} {blk : Block} {k : IntKind}
    {v : BitVec k.bits} (hb : m.blocks b = some blk)
    (hwr : Sem.writeVal m b off (.int k) (.int k v) = some m') :
    MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + k.bytes) := by
  have hwb := writeVal_int_writeBytes hb hwr
  refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hx => writeBytes_blocks_ne hwb hx, fun blk' hb' => ?_⟩
  rw [hb] at hb'; cases hb'
  refine ⟨_, writeBytes_blocks_eq hb hwb, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i hi => ?_⟩
  simp only [encodeInt_length]
  split
  · omega
  · rfl

theorem MemMutRange.refl (m : Mem) (b : BlockId) (lo hi : Nat) :
    MemMutRange m m b lo hi :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun blk hb => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ => rfl⟩⟩

theorem MemMutRange.trans {m1 m2 m3 : Mem} {b : BlockId} {lo hi : Nat}
    (h12 : MemMutRange m1 m2 b lo hi) (h23 : MemMutRange m2 m3 b lo hi) :
    MemMutRange m1 m3 b lo hi := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun x hx => (h23.2.1 x hx).trans (h12.2.1 x hx), ?_⟩
  intro blk1 hb1
  obtain ⟨blk2, hb2, hm12, hbytes12⟩ := h12.2.2 blk1 hb1
  obtain ⟨blk3, hb3, hm23, hbytes23⟩ := h23.2.2 blk2 hb2
  exact ⟨blk3, hb3, BlockMetaEq.trans hm12 hm23, fun i hi_out =>
    (hbytes23 i hi_out).trans (hbytes12 i hi_out)⟩

theorem MemMutRange.of_blockWrittenAt {m m' : Mem} {b : BlockId} {off : Int64}
    {bs : List MemByte} {pos lo hi : Nat}
    (hle : m.nextBlock ≤ m'.nextBlock)
    (hne : ∀ x, x ≠ b → m'.blocks x = m.blocks x)
    (hoff : off.toInt = (pos : Int)) (hlo : lo ≤ pos) (hhi : pos + bs.length ≤ hi)
    (hwr : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockWrittenAt blk blk' off bs) :
    MemMutRange m m' b lo hi := by
  refine ⟨hle, hne, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hwa⟩ := hwr blk hb
  refine ⟨blk', hb', hwa.1, fun i hi_out => ?_⟩
  have hnat : off.toInt.toNat = pos := by omega
  have hbi := hwa.2 i
  rw [hnat] at hbi
  have hnot : ¬ (pos ≤ i ∧ i < pos + bs.length) := by omega
  simpa [hnot] using hbi

theorem MemMutRange.post_ext {m m1 m2 : Mem} {b : BlockId} {lo hi : Nat}
    (h : MemMutRange m m1 b lo hi) (hle : m1.nextBlock ≤ m2.nextBlock)
    (heq : ∀ x, m2.blocks x = m1.blocks x) : MemMutRange m m2 b lo hi := by
  refine ⟨Nat.le_trans h.1 hle, fun x hx => (heq x).trans (h.2.1 x hx), ?_⟩
  intro blk hb
  obtain ⟨blk', hb', hm, hbytes⟩ := h.2.2 blk hb
  exact ⟨blk', (heq b).trans hb', hm, hbytes⟩

theorem MemMutRange.freeStack_fresh {m m' : Mem} {bid b : BlockId} {lo hi : Nat}
    (hnone : m.blocks bid = none) (hne : bid ≠ b)
    (hle : m.nextBlock ≤ m'.nextBlock)
    (hother : ∀ x, x ≠ bid → x ≠ b → m'.blocks x = m.blocks x)
    (hmut : ∀ blk, m.blocks b = some blk →
      ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
        ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i)
    (hstk : ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .stack) :
    MemMutRange m (m'.freeStack [bid]) b lo hi := by
  obtain ⟨blk_s, hbs, hks⟩ := hstk
  refine ⟨by rw [freeStack_nextBlock]; exact hle, fun x hx => ?_, ?_⟩
  · by_cases hxb : x = bid
    · subst x
      rw [freeStack_blocks_mem_stack m' [bid] (.head _) hbs hks, hnone]
    · rw [freeStack_blocks_not_mem m' [bid] (by simp [hxb]), hother x hxb hx]
  · intro blk hb
    obtain ⟨blk', hb', hm, hbytes⟩ := hmut blk hb
    exact ⟨blk', by rw [freeStack_blocks_not_mem m' [bid] (by simp [hne.symm])]; exact hb', hm, hbytes⟩

theorem MemMutRange.post_stack {m_clean m m' : Mem} {bs : List BlockId}
    {b : BlockId} {lo hi : Nat} {blk0 : Block}
    (hb_clean : m_clean.blocks b = some blk0)
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hmut : MemMutRange m m' b lo hi) :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ x ∈ bs, ∀ blk, m.blocks x = some blk → blk.kind = .stack → m'.blocks x = some blk) ∧
    (∀ x blk, m.blocks x = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks x = some blk' ∧ blk'.kind = .stack) := by
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb_clean; cases hb_clean
  refine ⟨hmut.1, ?_, ?_⟩
  · intro x hx blk hbx _
    have hne : x ≠ b := fun heq => hnb (heq ▸ hx)
    rw [hmut.2.1 x hne, hbx]
  · intro x blk hbx hstk
    by_cases hxb : x = b
    · subst x
      obtain ⟨blk', hbx', hm, _⟩ := hmut.2.2 blk hbx
      exact ⟨blk', hbx', hm.2.2.2.1.symm ▸ hstk⟩
    · rw [hmut.2.1 x hxb]
      exact ⟨blk, hbx, hstk⟩

theorem MemMutRange.post_drop {m_clean m m_after : Mem} {bs : List BlockId}
    {b : BlockId} {lo hi : Nat} {blk0 : Block}
    (hnb_next : m_clean.nextBlock ≤ m.nextBlock)
    (hb_clean : m_clean.blocks b = some blk0)
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (hmut : MemMutRange m m_after b lo hi) :
    MemMutRange m_clean (dropBlks m_after bs) b lo hi := by
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb_clean; cases hb_clean
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb_next hmut.1, fun x hx => ?_, ?_⟩
  · by_cases hmem : x ∈ bs
    · rw [dropBlks_blocks_mem _ _ hmem, habs x hmem]
    · rw [dropBlks_blocks_not_mem _ _ hmem, hmut.2.1 x hx, hagree x hmem]
  · intro blk hb
    have hbm : m.blocks b = some blk := (hagree b hnb).trans hb
    obtain ⟨blk', hb', hm, hbytes⟩ := hmut.2.2 blk hbm
    exact ⟨blk', by rw [dropBlks_blocks_not_mem _ _ hnb]; exact hb', hm, hbytes⟩

theorem ROByteBuf.of_memMut_ne {m m' : Mem} {b b2 : BlockId} {lo hi lo2 hi2 : Nat}
    (h : ROByteBuf m b lo hi) (hmut : MemMutRange m m' b2 lo2 hi2) (hne : b ≠ b2) :
    ROByteBuf m' b lo hi :=
  h.blocks_eq (hmut.2.1 b hne)

theorem ROByteBuf.of_memMut_disjoint {m m' : Mem} {b : BlockId} {lo hi lo2 hi2 : Nat}
    (h : ROByteBuf m b lo hi) (hmut : MemMutRange m m' b lo2 hi2)
    (hdisj : hi2 ≤ lo ∨ hi ≤ lo2) : ROByteBuf m' b lo hi := by
  rcases h with ⟨blk, hb, h1, h2, hbytes⟩
  obtain ⟨blk', hb', hmeta, hkeep⟩ := hmut.2.2 blk hb
  refine ⟨blk', hb', h1, hmeta.1.symm ▸ h2, fun i hlo hhi => ?_⟩
  rw [hkeep i (by omega)]
  exact hbytes i hlo hhi

theorem CursorBuf.of_memMut_ne {m m' : Mem} {b b2 : BlockId} {beg cur cap lo2 hi2 : Nat}
    (h : CursorBuf m b beg cur cap) (hmut : MemMutRange m m' b2 lo2 hi2) (hne : b ≠ b2) :
    CursorBuf m' b beg cur cap :=
  h.blocks_eq (hmut.2.1 b hne)

theorem CursorBuf.writeByte_advance {m : Mem} {b : BlockId} {off : Int64}
    {beg cur cap : Nat} {el : CTy}
    (h : CursorBuf m b beg cur cap) (hoff : off.toInt = (cur : Int))
    (hcur : cur < cap) (hnc : el.isConst = false) (hel : el.unqual = .int .u8)
    (bv : BitVec IntKind.u8.bits) :
    ∃ m', Sem.writeVal m b off el (.int .u8 bv) = some m' ∧
      CursorBuf m' b beg (cur + 1) cap ∧
      MemMutRange m m' b cur (cur + 1) := by
  rcases h with ⟨blk, hb, hperm, hbc, hcc, hcs, hbytes⟩
  have hcb : CursorBuf m b beg cur cap := ⟨blk, hb, hperm, hbc, hcc, hcs, hbytes⟩
  have h0 : 0 ≤ off.toInt := by omega
  have hal : Mem.isAligned blk off IntKind.u8.align = true := isAligned_one h0
  have hin : Mem.inBounds blk off (Mem.encodeInt .u8 bv).length = true :=
    inBounds_iff.mpr ⟨h0, by rw [encodeInt_length, hoff]; change cur + 1 ≤ blk.size; omega⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some (bs := Mem.encodeInt .u8 bv) hb hperm hin
  have hwr : Sem.writeVal m b off el (.int .u8 bv) = some m' := by
    unfold Sem.writeVal
    rw [hnc, hb, hel]
    dsimp only [CTy.unqual, CTy.intKind?, Sem.valAsInt?, IntKind.signed, bind, Option.bind, guard, Pure.pure]
    simp only [Bool.not_false, ↓reduceIte, hal, Bool.false_eq_true, bitVec_ofInt_toNat]
    exact hwb
  have hb' := writeBytes_blocks_eq hb hwb
  have hwa : BlockWrittenAt blk
      { blk with bytes := (fun i =>
        if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + (Mem.encodeInt .u8 bv).length then
          (Mem.encodeInt .u8 bv)[i - off.toInt.toNat]?.getD .undef
        else blk.bytes i) }
      off (Mem.encodeInt .u8 bv) := ⟨BlockMetaEq.refl blk, fun _ => rfl⟩
  have hcb' : CursorBuf m' b beg (cur + 1) cap := by
    refine hcb.write_advance hb hb' hwa hoff
      (by rw [encodeInt_length]; change cur + 1 ≤ cap; omega)
      (by rw [encodeInt_length]; exact Nat.le_refl _) ?_
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨UInt8.ofNat (bv.toNat % 256), by
      have hb8 : IntKind.u8.bits / 8 = 1 := rfl
      simp [Mem.encodeInt, IntKind.bytes, hb8]⟩
  have hmut : MemMutRange m m' b cur (cur + 1) :=
    MemMutRange.of_blockWrittenAt (bs := Mem.encodeInt .u8 bv)
      (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff (Nat.le_refl _)
      (by rw [encodeInt_length]; exact Nat.le_refl _)
      (fun blk0 hb0 => by
        rw [hb, Option.some.injEq] at hb0; subst blk0
        exact ⟨_, hb', hwa⟩)
  exact ⟨m', hwr, hcb', hmut⟩

theorem MemUnchanged.freeStack_fresh {m m' : Mem} {bid : BlockId}
    (hnone : m.blocks bid = none)
    (hle : m.nextBlock ≤ m'.nextBlock)
    (hother : ∀ x, x ≠ bid → m'.blocks x = m.blocks x)
    (hstk : ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .stack) :
    MemUnchanged m (m'.freeStack [bid]) := by
  obtain ⟨blk, hb, hk⟩ := hstk
  refine ⟨by rw [freeStack_nextBlock]; exact hle, fun x => ?_⟩
  by_cases hxb : x = bid
  · subst x
    rw [freeStack_blocks_mem_stack m' [bid] (.head _) hb hk, hnone]
  · rw [freeStack_blocks_not_mem m' [bid] (by simp [hxb]), hother x hxb]

/-! ## 4. Small VCGen Helpers (`vcBinary`, `memcpy` Coercion, `StackU64Slot`, `SpecEnv`) -/

theorem vcBinary_ptr_sub_int {cfg tags m b o k2 bv2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 K =
      match Sem.applyBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_ptr_ptr_lt {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      match Sem.applyBinary cfg tags m .lt (.ptr b1 o1) t1 (.ptr b2 o2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.lt == .eq || BinOp.lt == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_ptr_ptr_le {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .le (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      match Sem.applyBinary cfg tags m .le (.ptr b1 o1) t1 (.ptr b2 o2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.le == .eq || BinOp.le == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_ptr_ptr_ge {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ge (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      match Sem.applyBinary cfg tags m .ge (.ptr b1 o1) t1 (.ptr b2 o2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.ge == .eq || BinOp.ge == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_ptr_ptr_gt {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      match Sem.applyBinary cfg tags m .gt (.ptr b1 o1) t1 (.ptr b2 o2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.gt == .eq || BinOp.gt == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_ptr_ptr_sub {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      match Sem.applyBinary cfg tags m .sub (.ptr b1 o1) t1 (.ptr b2 o2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem vcBinary_int {cfg tags m op k1 k2} {v1 : BitVec k1.bits} {v2 : BitVec k2.bits}
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m op (.int k1 v1) (.int k1) (.int k2 v2) (.int k2) K =
      ((vcIntBinOp op k1 v1 k2 v2).fst ∧
        K (vcIntBinOp op k1 v1 k2 v2).snd.fst (vcIntBinOp op k1 v1 k2 v2).snd.snd) := rfl

theorem coerceCallArgs_memcpy {m : Mem} {bd bs : BlockId} {od os_ : Int64}
    {t1 t2 t3 : CTy} {k : IntKind} {bv : BitVec k.bits} :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
        [(Val.ptr bd od, t1), (Val.ptr bs os_, t2), (Val.int k bv, t3)] =
      some [.ptr bd od, .ptr bs os_,
        .int .u64 (BitVec.ofInt IntKind.u64.bits (if k.signed then bv.toInt else (bv.toNat : Int)))] := by
  unfold Sem.coerceCallArgs
  change (do let _ ← guard (([(Val.ptr bd od, t1), (Val.ptr bs os_, t2), (Val.int k bv, t3)]).length == 3)
             let a0 ← Sem.castVal m (.ptr .void) (.ptr bd od)
             let a1 ← Sem.castVal m (.ptr (.const_ .void)) (.ptr bs os_)
             let a2 ← Sem.castVal m (.int .u64) (.int k bv)
             pure [a0, a1, a2]) = _
  have hc0 : Sem.castVal m (.ptr .void) (.ptr bd od) = some (.ptr bd od) :=
    castVal_ptr_ptr m .void bd od
  have hc1 : Sem.castVal m (.ptr (.const_ .void)) (.ptr bs os_) = some (.ptr bs os_) :=
    castVal_ptr_ptr m (.const_ .void) bs os_
  have hc2 : Sem.castVal m (.int .u64) (.int k bv) =
      some (.int .u64 (BitVec.ofInt IntKind.u64.bits (if k.signed then bv.toInt else (bv.toNat : Int)))) :=
    castVal_int m .u64 k bv
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, guard_true,
    hc0, hc1, hc2, bind, Option.bind, pure, Pure.pure]

/-- 8-byte aligned `.rw` `.stack` slot for an address-taken `u64` local variable. -/
def StackU64Slot (m : Mem) (bid : BlockId) : Prop :=
  ∃ blk, m.blocks bid = some blk ∧ blk.size = 8 ∧ blk.align = 8 ∧
    blk.perm = .rw ∧ blk.kind = .stack ∧ blk.baseAddr.toNat % 8 = 0

private theorem int64_toInt_zero : (0 : Int64).toInt = 0 := by decide

private theorem writeVal_u64_of_writeBytes {m m' : Mem} {bid : BlockId} {blk : Block} {ty : CTy}
    {v : BitVec IntKind.u64.bits}
    (hb : m.blocks bid = some blk) (hnc : ty.isConst = false) (hu : ty.unqual = .int .u64)
    (hal : Mem.isAligned blk 0 IntKind.u64.align = true)
    (hwb : m.writeBytes bid 0 (Mem.encodeInt .u64 v) = some m') :
    Sem.writeVal m bid 0 ty (.int .u64 v) = some m' := by
  unfold Sem.writeVal
  rw [hnc, hb, hu]
  dsimp only [CTy.unqual, CTy.intKind?, Sem.valAsInt?, IntKind.signed, bind, Option.bind, guard, Pure.pure]
  simp only [Bool.not_false, ↓reduceIte, hal, Bool.false_eq_true, bitVec_ofInt_toNat]
  exact hwb

theorem writeVal_allocAt_u64 {tags : TypeEnv} {m : Mem} {bid : BlockId}
    (hle : m.nextBlock ≤ bid) {base : UInt64} {ty : CTy}
    (hty : ty.unqual = .int .u64)
    (hba : base.toNat % max 1 (alignofTy tags ty) = 0) (v : BitVec IntKind.u64.bits) :
    let hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit := by
      rw [← sizeofTy_unqual, hty, sizeofTy_int]; decide
    let hal : 0 < max 1 (alignofTy tags ty) := by
      rw [← alignofTy_unqual, hty, alignofTy_int]; decide
    let m1 := allocAt m bid hle (max 1 (sizeofTy tags ty))
      (max 1 (alignofTy tags ty)) .rw .stack base (fun _ => .undef) hsz hal hba
    ∃ m2,
      Sem.writeVal m1 bid 0 ty.stripConst (.int .u64 v) = some m2 ∧
      m2.nextBlock = bid + 1 ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      StackU64Slot m2 bid ∧
      Sem.readVal tags m2 bid 0 ty = some (.int .u64 v) ∧
      Sem.readVal tags m2 bid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat IntKind.u8.bits (v.toNat % 256))) := by
  intro hsz hal m1
  have hsz_eq : max 1 (sizeofTy tags ty) = 8 := by
    rw [← sizeofTy_unqual, hty, sizeofTy_int]; decide
  have hal_eq : max 1 (alignofTy tags ty) = 8 := by
    rw [← alignofTy_unqual, hty, alignofTy_int]; decide
  let blk0 : Block := ⟨max 1 (sizeofTy tags ty), max 1 (alignofTy tags ty),
      .rw, .stack, base, (fun _ => .undef), hsz, hal, hba⟩
  have hm1_blk : m1.blocks bid = some blk0 := allocAt_blocks_eq m bid hle _ _ _ _ _ _ hsz hal hba
  have hty_sc_nc : ty.stripConst.isConst = false := stripConst_isConst ty
  have hty_sc_u : ty.stripConst.unqual = .int .u64 := by rw [stripConst_unqual, hty]
  have hal_blk : Mem.isAligned blk0 0 IntKind.u64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_toInt_zero]; decide, by decide, ?_⟩
    rw [int64_toInt_zero, Int.toNat_zero, Nat.add_zero]
    change base.toNat % 8 = 0
    simpa [blk0, hal_eq] using hba
  have hin_blk : Mem.inBounds blk0 0 (Mem.encodeInt .u64 v).length = true := by
    rw [encodeInt_length, inBounds_iff]
    exact ⟨by rw [int64_toInt_zero]; decide,
      by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; change 8 ≤ max 1 (sizeofTy tags ty); omega⟩
  obtain ⟨m2, hwb⟩ := writeBytes_eq_some hm1_blk rfl hin_blk
  have hwr_sc := writeVal_u64_of_writeBytes hm1_blk hty_sc_nc hty_sc_u hal_blk hwb
  have hwr_u64 := writeVal_u64_of_writeBytes hm1_blk (ty := .int .u64) rfl rfl hal_blk hwb
  have hrd_u64_raw := readVal_writeVal_same_int tags hm1_blk hwr_u64
  have hrd_ty : Sem.readVal tags m2 bid 0 ty = some (.int .u64 v) := by
    unfold Sem.readVal at hrd_u64_raw ⊢
    rw [← cty_unqual_idem ty, hty]
    exact hrd_u64_raw
  have hm2_blk := writeBytes_blocks_eq hm1_blk hwb
  have hrd_bytes1 : m2.readBytes bid 0 1 = some [.byte (UInt8.ofNat (v.toNat % 256))] := by
    have hin1 : Mem.inBounds blk0 0 1 = true := by
      rw [inBounds_iff]
      exact ⟨by rw [int64_toInt_zero]; decide,
        by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; change 1 ≤ max 1 (sizeofTy tags ty); omega⟩
    rw [readBytes_of_bounds hm2_blk (by simpa [Mem.inBounds] using hin1)]
    simp [int64_toInt_zero, Mem.encodeInt, show IntKind.u64.bytes = 8 from rfl]
  have hrd_u8 : Sem.readVal tags m2 bid 0 (.int .u8) =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits (v.toNat % 256))) := by
    unfold Sem.readVal
    change (do let blk ← m2.blocks bid
               let _ ← guard (Mem.isAligned blk 0 1 = true)
               let bs ← m2.readBytes bid 0 1
               let v0 ← Mem.decodeInt .u8 bs
               pure (Val.int .u8 v0)) = _
    rw [hm2_blk]
    have hal1 := isAligned_one (blk := { blk0 with bytes := (fun i =>
      if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + (Mem.encodeInt .u64 v).length then
        (Mem.encodeInt .u64 v)[i - (0 : Int64).toInt.toNat]?.getD .undef
      else blk0.bytes i) }) (by rw [int64_toInt_zero]; decide)
    simp only [hal1, guard_true, hrd_bytes1, decodeInt_u8_byte, bind, Option.bind, pure, Pure.pure]
    congr 2
  refine ⟨m2, hwr_sc, by rw [writeBytes_nextBlock hwb]; rfl, ?_, ?_, hrd_ty, hrd_u8⟩
  · intro x hne
    rw [writeBytes_blocks_ne hwb hne, allocAt_blocks_ne (hne := hne)]
  · refine ⟨_, hm2_blk, hsz_eq, hal_eq, rfl, rfl, ?_⟩
    simpa [blk0, hal_eq] using hba

theorem StackU64Slot.validWritableRange_8 {m : Mem} {bid : BlockId}
    (h : StackU64Slot m bid) : Libc.validWritableRange m bid 0 8 = true := by
  rcases h with ⟨blk, hb, hsz, _, hperm, _, _⟩
  exact validWritableRange_iff.mpr ⟨blk, hb, hperm,
    inBounds_iff.mpr ⟨by rw [int64_toInt_zero]; decide,
      by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; omega⟩⟩

theorem StackU64Slot.readBytes_8 {m : Mem} {bid : BlockId}
    (h : StackU64Slot m bid) : ∃ bs, m.readBytes bid 0 8 = some bs ∧ bs.length = 8 := by
  rcases h with ⟨blk, hb, hsz, _, _, _, _⟩
  have hin : Mem.inBounds blk 0 8 = true :=
    inBounds_iff.mpr ⟨by rw [int64_toInt_zero]; decide,
      by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; omega⟩
  exact ⟨_, readBytes_of_bounds hb hin, by simp⟩

theorem StackU64Slot.writeVal_u64 {tags : TypeEnv} {m : Mem} {bid : BlockId} {ty : CTy}
    (h : StackU64Slot m bid) (hty : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (v : BitVec IntKind.u64.bits) :
    ∃ m', Sem.writeVal m bid 0 ty (.int .u64 v) = some m' ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ bid → m'.blocks x = m.blocks x) ∧
      StackU64Slot m' bid ∧
      Sem.readVal tags m' bid 0 ty = some (.int .u64 v) ∧
      ∃ bs, m'.readBytes bid 0 8 = some bs ∧ bs.length = 8 ∧
        ∀ x ∈ bs, ∃ u : UInt8, x = .byte u := by
  rcases h with ⟨blk, hb, hsz, hal, hperm, hkind, hba⟩
  have hal8 : Mem.isAligned blk 0 IntKind.u64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_toInt_zero]; decide, by decide, ?_⟩
    rw [int64_toInt_zero, Int.toNat_zero, Nat.add_zero]
    exact hba
  have hin8 : Mem.inBounds blk 0 (Mem.encodeInt .u64 v).length = true := by
    rw [encodeInt_length, inBounds_iff]
    exact ⟨by rw [int64_toInt_zero]; decide,
      by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; change 8 ≤ blk.size; omega⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some (bs := Mem.encodeInt .u64 v) hb hperm hin8
  have hwr := writeVal_u64_of_writeBytes hb hnc hty hal8 hwb
  have hwr_u64 := writeVal_u64_of_writeBytes hb (ty := .int .u64) rfl rfl hal8 hwb
  have hrd_raw := readVal_writeVal_same_int tags hb hwr_u64
  have hrd : Sem.readVal tags m' bid 0 ty = some (.int .u64 v) := by
    unfold Sem.readVal at hrd_raw ⊢
    rw [← cty_unqual_idem ty, hty]
    exact hrd_raw
  have hb' := writeBytes_blocks_eq hb hwb
  have hlen_enc : (Mem.encodeInt .u64 v).length = 8 := rfl
  refine ⟨m', hwr, writeBytes_nextBlock hwb, fun x hne => writeBytes_blocks_ne hwb hne,
    ⟨_, hb', hsz, hal, hperm, hkind, hba⟩, hrd, Mem.encodeInt .u64 v,
    by simpa [hlen_enc] using readBytes_writeBytes_same hb hwb, hlen_enc, ?_⟩
  intro x hx
  simp only [Mem.encodeInt, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact ⟨_, rfl⟩

theorem StackU64Slot.readVal_u64_of_concrete {tags : TypeEnv} {m : Mem} {bid : BlockId} {ty : CTy}
    (h : StackU64Slot m bid) (hty : ty.unqual = .int .u64)
    (hconcr : ∀ i < 8, ∃ blk, m.blocks bid = some blk ∧ ∃ u : UInt8, blk.bytes i = .byte u) :
    ∃ bv : BitVec 64, Sem.readVal tags m bid 0 ty = some (.int .u64 bv) := by
  rcases h with ⟨blk, hb, hsz, _, _, _, hba⟩
  have hal8 : Mem.isAligned blk 0 IntKind.u64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [int64_toInt_zero]; decide, by decide, ?_⟩
    rw [int64_toInt_zero, Int.toNat_zero, Nat.add_zero]
    exact hba
  have hin8 : Mem.inBounds blk 0 IntKind.u64.bytes = true :=
    inBounds_iff.mpr ⟨by rw [int64_toInt_zero]; decide,
      by rw [int64_toInt_zero, Int.toNat_zero, Nat.zero_add]; change 8 ≤ blk.size; omega⟩
  have hc : ∀ i < IntKind.u64.bytes, ∃ u : UInt8, blk.bytes ((0 : Int64).toInt.toNat + i) = .byte u := by
    intro i hi
    obtain ⟨blk1, hb1, u, hu⟩ := hconcr i hi
    rw [hb, Option.some.injEq] at hb1
    subst blk1
    exact ⟨u, by simpa [int64_toInt_zero] using hu⟩
  obtain ⟨bv, hrd⟩ := readVal_int_of_bytes tags hb hal8 hin8 hc
  refine ⟨bv, ?_⟩
  unfold Sem.readVal at hrd ⊢
  rw [← cty_unqual_idem ty, hty]
  exact hrd

/-! ## 5. Lightweight `SpecEnv` Combinators -/

def SpecEnv.empty (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    SpecEnv prog cfg ext :=
  fun _ => none

@[simp] theorem SpecEnv.empty_apply (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : String) :
    SpecEnv.empty prog cfg ext s = none := rfl

def SpecEnv.insert {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : CallSpec prog cfg ext) (specs : SpecEnv prog cfg ext) : SpecEnv prog cfg ext :=
  fun sym => if sym == c.sym then some c else specs sym

@[simp] theorem SpecEnv.insert_apply {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : CallSpec prog cfg ext) (specs : SpecEnv prog cfg ext) (sym : String) :
    SpecEnv.insert c specs sym = if sym == c.sym then some c else specs sym := rfl

theorem vcCast_mono {m : Mem} {target : CTy} {v : Val} {K1 K2 : Val → CTy → Prop}
    (h : vcCast m target v K1) (himp : ∀ cv ct, K1 cv ct → K2 cv ct) :
    vcCast m target v K2 := by
  unfold vcCast at h ⊢
  cases hpc : vcPureCast? target v with
  | some rv => simp only [hpc] at h; exact himp rv target h
  | none =>
    simp only [hpc] at h
    cases hcv : Sem.castVal m target v with
    | none => simp [hcv] at h
    | some rv => simp only [hcv] at h; exact himp rv target h

private theorem vcBinary_else_mono {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {v1 : Val} {t1 : CTy} {v2 : Val} {t2 : CTy} {K1 K2 : Val → CTy → Prop}
    (h : if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
        match vcPtrEqBool? v1 v2 with
        | some eq => let b := if op == .eq then eq else !eq; K1 (.int .i32 (if b then 1 else 0)) (.int .i32)
        | none => False
      else match Sem.applyBinary cfg tags m op v1 t1 v2 t2 with
        | some (rv, rt) => K1 rv rt | none => False)
    (himp : ∀ rv rt, K1 rv rt → K2 rv rt) :
    if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
      match vcPtrEqBool? v1 v2 with
      | some eq => let b := if op == .eq then eq else !eq; K2 (.int .i32 (if b then 1 else 0)) (.int .i32)
      | none => False
    else match Sem.applyBinary cfg tags m op v1 t1 v2 t2 with
      | some (rv, rt) => K2 rv rt | none => False := by
  by_cases hcond : ((t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne)) = true
  · simp only [hcond, ↓reduceIte] at h ⊢
    cases hpe : vcPtrEqBool? v1 v2 with
    | none => simp [hpe] at h
    | some eq => simp only [hpe] at h ⊢; exact himp _ _ h
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hab : Sem.applyBinary cfg tags m op v1 t1 v2 t2 with
    | none => simp [hab] at h
    | some p => simp only [hab] at h ⊢; exact himp _ _ h

theorem vcBinary_mono {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {v1 : Val} {t1 : CTy} {v2 : Val} {t2 : CTy} {K1 K2 : Val → CTy → Prop}
    (h : vcBinary cfg tags m op v1 t1 v2 t2 K1) (himp : ∀ rv rt, K1 rv rt → K2 rv rt) :
    vcBinary cfg tags m op v1 t1 v2 t2 K2 := by
  unfold vcBinary at h ⊢
  cases v1 <;> cases v2 <;> cases ht1 : t1.intKind? <;> cases ht2 : t2.intKind? <;>
    simp only [ht1, ht2] at h ⊢
  all_goals first | exact vcBinary_else_mono h himp | exact ⟨h.1, himp _ _ h.2⟩

end VCGen
