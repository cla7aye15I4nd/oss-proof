import Zlib.Proof.Deflate.WinBase

/-!
# Shared Byte-Exact Struct Framing, `u16` Array Helpers, and `lm_init` Invariant Assembly
(`Zlib.Proof.DeflateWinHelpers`)

Provides:
1. Even-offset `u16` array pointer arithmetic, `Sem.writeVal` / `Sem.readVal`, and `CLEAR_HASH`
   zeroing lemmas (`int64_ofNat_toInt_dw`, `evalPtrAdd_u16_even`, `writeVal_u16_even_spec`,
   `clear_hash_head_zero`).
2. `readVal_eq_of_bytes_agree_dw`, `StBytesOutside`, and `SymHeap1B` (`SymHeap1` paired with
   byte-exact preservation outside `written`, preserving embedded tree/descriptor arrays in
   `internal_state` without re-proving individual sub-reads).
3. `lmInit_assemble_post`: pure postcondition & `DeflateStateInv'` assembly theorem for `lm_init`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## 1. Even-Offset `u16` Array & `CLEAR_HASH` Memory Helpers -/

theorem int64_ofNat_toInt_dw {n : Nat} (hlt : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have heq : Int64.ofNat n = Int64.ofInt (n : Int) :=
    congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n).symm
  rw [heq]
  exact int64_ofInt_toInt (by omega) (by omega)

theorem evalPtrAdd_u16_even {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {k : Nat}
    (hb : m.blocks b = some blk) (hsz : 2 * k ≤ blk.size) (hel : el.unqual = .int .u16) :
    Sem.evalPtrAdd cfg tags m (.ptr b 0) el (k : Int) = some (.ptr b (Int64.ofNat (2 * k))) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hsz_el : sizeofTy tags el = 2 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; rfl
  by_cases hkz : ((k : Int) == 0 && cfg.allowAddZeroAny) = true
  · have hk0 : k = 0 := by
      have h1 := (Bool.and_eq_true _ _).mp hkz |>.1
      have h2 : (k : Int) = 0 := by simpa using h1
      omega
    subst hk0; unfold Sem.evalPtrAdd; rw [hkz]; rfl
  · have hkz_f : ((k : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    have hmax2 : max (1 : Int) (2 : Nat) = 2 := by decide
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz_el,
      show (0 : Int64).toInt = 0 from rfl, Int.zero_add, hmax2,
      bind, Option.bind, guard, Pure.pure]
    have hg : (0 ≤ (k : Int) * 2 && (k : Int) * 2 ≤ (blk.size : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hg]; simp only [↓reduceIte, Option.some.injEq]
    rw [show (k : Int) * 2 = ((2 * k : Nat) : Int) by omega]
    exact congrArg (Val.ptr b) (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 (2 * k)))

theorem readVal_u16_of_zero_bytes {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {k : Nat}
    (hb : m.blocks b = some blk) (heven : blk.baseAddr.toNat % 2 = 0)
    (hk : 2 * k + 2 ≤ blk.size)
    (hz0 : blk.bytes (2 * k) = .byte 0) (hz1 : blk.bytes (2 * k + 1) = .byte 0) :
    Sem.readVal tags m b (Int64.ofNat (2 * k)) (.int .u16) = some (.int .u16 0#16) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff := int64_ofNat_toInt_dw (n := 2 * k) (by omega)
  have hnat : (Int64.ofNat (2 * k)).toInt.toNat = 2 * k := by rw [hoff, Int.toNat_natCast]
  have hal := isAligned_u16_of_baseEven (k := k) heven (by omega)
  have hin : Mem.inBounds blk (Int64.ofNat (2 * k)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb : m.readBytes b (Int64.ofNat (2 * k)) 2 = some [.byte 0, .byte 0] := by
    rw [readBytes_of_bounds hb hin, hnat]
    change some [blk.bytes (2 * k + 0), blk.bytes (2 * k + 1)] = some [.byte 0, .byte 0]
    rw [Nat.add_zero, hz0, hz1]
  have hdec : Mem.decodeInt .u16 [.byte 0, .byte 0] = some 0#16 := rfl
  unfold Sem.readVal
  dsimp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits]
  simp only [hb, hal, guard_true, hrb, hdec, bind, Option.bind, pure, Pure.pure]

theorem writeVal_u16_even_spec {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {ty : CTy} {k : Nat} {val : BitVec 16}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (heven : blk.baseAddr.toNat % 2 = 0) (hk : 2 * k + 2 ≤ blk.size)
    (hty : ty.unqual = .int .u16) (hnc : ty.isConst = false) :
    ∃ m' blk',
      Sem.writeVal m b (Int64.ofNat (2 * k)) ty (.int .u16 val) = some m' ∧
      m'.blocks b = some blk' ∧
      BlockWrittenAt blk blk' (Int64.ofNat (2 * k)) (Mem.encodeInt .u16 val) ∧
      MemMutRange m m' b (2 * k) (2 * k + 2) ∧
      Sem.readVal tags m' b (Int64.ofNat (2 * k)) (.int .u16) = some (.int .u16 val) ∧
      (∀ j, j ≠ k → 2 * j + 2 ≤ blk.size →
        Sem.readVal tags m' b (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal tags m b (Int64.ofNat (2 * j)) (.int .u16)) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff := int64_ofNat_toInt_dw (n := 2 * k) (by omega)
  have hnat : (Int64.ofNat (2 * k)).toInt.toNat = 2 * k := by rw [hoff, Int.toNat_natCast]
  have hal := isAligned_u16_of_baseEven (k := k) heven (by omega)
  have hlen : (Mem.encodeInt .u16 val).length = 2 := encodeInt_length .u16 val
  have hin : Mem.inBounds blk (Int64.ofNat (2 * k)) (Mem.encodeInt .u16 val).length = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat, hlen]; exact hk⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hrw hin
  obtain ⟨hnext, hother, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
  rw [hb] at hb0; cases hb0
  have hval_id : BitVec.ofInt 16 (val.toNat : Int) = val := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwv : Sem.writeVal m b (Int64.ofNat (2 * k)) ty (.int .u16 val) = some m' := by
    unfold Sem.writeVal
    rw [hnc, hty]
    dsimp only [CTy.unqual, CTy.intKind?, Sem.valAsInt?, IntKind.signed, IntKind.align, IntKind.bytes, IntKind.bits]
    simp only [Bool.not_false, hb, hal, guard_true, Bool.false_eq_true, ↓reduceIte, hval_id, bind, Option.bind]
    exact hwb
  have hmut : MemMutRange m m' b (2 * k) (2 * k + 2) := by
    refine ⟨by rw [hnext]; exact Nat.le_refl _, hother, fun blk1 hb1 => ?_⟩
    rw [hb] at hb1; cases hb1
    refine ⟨blk', hb', hwa.1, fun idx hout => ?_⟩
    have hbw := hwa.2 idx
    rw [hnat, hlen] at hbw
    have hnr : ¬ (2 * k ≤ idx ∧ idx < 2 * k + 2) := by omega
    simp only [hnr, ↓reduceIte] at hbw
    exact hbw
  have hrd_same : Sem.readVal tags m' b (Int64.ofNat (2 * k)) (.int .u16) = some (.int .u16 val) := by
    have hal' : Mem.isAligned blk' (Int64.ofNat (2 * k)) 2 = true := hwa.isAligned.trans hal
    have hrb' := hwa.readBytes_same hb' hin
    rw [hlen] at hrb'
    have hdec := decodeInt_encodeInt .u16 val
    unfold Sem.readVal
    dsimp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits]
    simp only [hb', hal', guard_true, hrb', hdec, bind, Option.bind, pure, Pure.pure]
  refine ⟨m', blk', hwv, hb', hwa, hmut, hrd_same, fun j hne hj => ?_⟩
  have hoff_j := int64_ofNat_toInt_dw (n := 2 * j) (by omega)
  have hnat_j : (Int64.ofNat (2 * j)).toInt.toNat = 2 * j := by rw [hoff_j, Int.toNat_natCast]
  have hal_eq : Mem.isAligned blk' (Int64.ofNat (2 * j)) 2 = Mem.isAligned blk (Int64.ofNat (2 * j)) 2 :=
    hwa.isAligned
  have hin_j : Mem.inBounds blk (Int64.ofNat (2 * j)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat_j]; exact hj⟩
  have hin_j' : Mem.inBounds blk' (Int64.ofNat (2 * j)) 2 = true := hwa.inBounds.trans hin_j
  have hrb_eq : m'.readBytes b (Int64.ofNat (2 * j)) 2 = m.readBytes b (Int64.ofNat (2 * j)) 2 := by
    rw [readBytes_of_bounds hb' hin_j', readBytes_of_bounds hb hin_j]
    apply congrArg some
    apply List.map_congr_left
    intro d hd
    have hd_lt := List.mem_range.mp hd
    have hbw := hwa.2 ((Int64.ofNat (2 * j)).toInt.toNat + d)
    rw [hnat, hlen, hnat_j] at hbw
    have hnr : ¬ (2 * k ≤ 2 * j + d ∧ 2 * j + d < 2 * k + 2) := by omega
    simp only [hnr, ↓reduceIte] at hbw
    rw [hnat_j]
    exact hbw
  have h2_eq : IntKind.u16.align = 2 := rfl
  have hb2_eq : IntKind.u16.bytes = 2 := rfl
  unfold Sem.readVal
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
  rw [hb', hb, h2_eq, hb2_eq]
  dsimp only
  rw [hal_eq, hrb_eq]

theorem clear_hash_head_zero {tags : TypeEnv} {m m1 m2 : Mem} {b : BlockId}
    {hblk hblk1 hblk2 : Block} {hsize : Nat}
    (hhpos : 1 ≤ hsize) (hhsz : 2 * hsize ≤ hblk.size)
    (heven : hblk.baseAddr.toNat % 2 = 0)
    (hb : m.blocks b = some hblk)
    (_hb1 : m1.blocks b = some hblk1)
    (hb2 : m2.blocks b = some hblk2)
    (hmut1 : MemMutRange m m1 b (2 * (hsize - 1)) (2 * (hsize - 1) + 2))
    (hwa1 : BlockWrittenAt hblk hblk1 (Int64.ofNat (2 * (hsize - 1))) (Mem.encodeInt .u16 0#16))
    (hnext2 : m1.nextBlock ≤ m2.nextBlock)
    (hother2 : ∀ x, x ≠ b → m2.blocks x = m1.blocks x)
    (hwa2 : BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (.byte 0))) :
    MemMutRange m m2 b 0 (2 * hsize) ∧
    (∀ i < hsize, Sem.readVal tags m2 b (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) := by
  have hlim := hblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hmeta02 : BlockMetaEq hblk hblk2 := hwa1.1.trans hwa2.1
  have hnat1 : (Int64.ofNat (2 * (hsize - 1))).toInt.toNat = 2 * (hsize - 1) := by
    rw [int64_ofNat_toInt_dw (by omega), Int.toNat_natCast]
  have henc0 : Mem.encodeInt .u16 0#16 = [.byte 0, .byte 0] := by decide
  have hmut02 : MemMutRange m m2 b 0 (2 * hsize) := by
    refine ⟨Nat.le_trans hmut1.1 hnext2, fun x hx => (hother2 x hx).trans (hmut1.2.1 x hx),
      fun blk0 hb0 => ?_⟩
    rw [hb] at hb0; cases hb0
    refine ⟨hblk2, hb2, hmeta02, fun idx hout => ?_⟩
    have hbw2 := hwa2.2 idx
    have hbw1 := hwa1.2 idx
    rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add, List.length_replicate] at hbw2
    rw [hnat1, henc0] at hbw1
    have hnr2 : ¬ (0 ≤ idx ∧ idx < 2 * (hsize - 1)) := by omega
    have hnr1 : ¬ (2 * (hsize - 1) ≤ idx ∧ idx < 2 * (hsize - 1) + ([MemByte.byte 0, .byte 0]).length) := by
      change ¬ (2 * (hsize - 1) ≤ idx ∧ idx < 2 * (hsize - 1) + 2); omega
    simp only [hnr2, ↓reduceIte] at hbw2
    simp only [hnr1, ↓reduceIte] at hbw1
    exact hbw2.trans hbw1
  have hzero_bytes : ∀ j < 2 * hsize, hblk2.bytes j = .byte 0 := by
    intro j hj
    have hbw2 := hwa2.2 j
    rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add, List.length_replicate] at hbw2
    by_cases hj_lo : j < 2 * (hsize - 1)
    · have hr : 0 ≤ j ∧ j < 2 * (hsize - 1) := ⟨Nat.zero_le _, hj_lo⟩
      simp only [hr, and_self, ↓reduceIte, Nat.sub_zero,
        List.getElem?_replicate, Option.getD_some] at hbw2
      exact hbw2
    · have hnr2 : ¬ (0 ≤ j ∧ j < 2 * (hsize - 1)) := by omega
      simp only [hnr2, ↓reduceIte] at hbw2
      have hbw1 := hwa1.2 j
      rw [hnat1, henc0] at hbw1
      have hr1 : 2 * (hsize - 1) ≤ j ∧ j < 2 * (hsize - 1) + ([MemByte.byte 0, .byte 0]).length := by
        change 2 * (hsize - 1) ≤ j ∧ j < 2 * (hsize - 1) + 2; omega
      simp only [hr1, and_self, ↓reduceIte] at hbw1
      rcases (by omega : j - 2 * (hsize - 1) = 0 ∨ j - 2 * (hsize - 1) = 1) with hd0 | hd1
      · rw [hbw2, hbw1, hd0]; rfl
      · rw [hbw2, hbw1, hd1]; rfl
  refine ⟨hmut02, fun i hi => ?_⟩
  have heven2 : hblk2.baseAddr.toNat % 2 = 0 := by rw [hmeta02.2.2.2.2]; exact heven
  have hsz2 : 2 * i + 2 ≤ hblk2.size := by rw [hmeta02.1]; omega
  exact readVal_u16_of_zero_bytes hb2 heven2 hsz2
    (hzero_bytes (2 * i) (by omega)) (hzero_bytes (2 * i + 1) (by omega))

theorem LocalEffect.trans_noAlloc {m1 m2 m3 : Mem} {os : OSState}
    {mr1 mr2 mr : List (BlockId × Nat × Nat)} {S1 S2 S : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os os mr1 S1 (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os mr2 S2 (fun _ => False) (fun _ => False))
    (hmr1 : ∀ b i, InMutRanges mr1 b i → InMutRanges mr b i)
    (hmr2 : ∀ b i, InMutRanges mr2 b i → InMutRanges mr b i)
    (ht1 : ∀ b, TouchesBlock mr1 b → TouchesBlock mr b)
    (ht2 : ∀ b, TouchesBlock mr2 b → TouchesBlock mr b)
    (hs1 : ∀ b, S1 b → S b) (hs2 : ∀ b, S2 b → S b) :
    LocalEffect m1 m3 os os mr S (fun _ => False) (fun _ => False) := by
  rcases h12 with ⟨hn12, _, hp12, hm12, _, ha12⟩
  rcases h23 with ⟨hn23, _, hp23, hm23, _, ha23⟩
  refine ⟨Nat.le_trans hn12 hn23, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
  · intro b hs hnt hns _
    have hnt1 := fun h => hnt (ht1 b h)
    have hns1 := fun h => hns (hs1 b h)
    have hnt2 := fun h => hnt (ht2 b h)
    have hns2 := fun h => hns (hs2 b h)
    have heq12 := hp12 b hs hnt1 hns1 id
    exact (hp23 b (by rw [heq12]; exact hs) hnt2 hns2 id).trans heq12
  · intro b blk1 hb1 _ _
    have hs1_b : (m1.blocks b).isSome = true := by simp [hb1]
    have hex2 : ∃ blk2, m2.blocks b = some blk2 ∧ BlockMetaEq blk1 blk2 ∧
        (¬ S1 b → ∀ i, ¬ InMutRanges mr1 b i → blk2.bytes i = blk1.bytes i) := by
      by_cases htm1 : TouchesBlock mr1 b ∨ S1 b
      · exact hm12 b blk1 hb1 htm1 id
      · have hnot1 := not_or.mp htm1
        exact ⟨blk1, (hp12 b hs1_b hnot1.1 hnot1.2 id).trans hb1, BlockMetaEq.refl blk1, fun _ _ _ => rfl⟩
    obtain ⟨blk2, hb2, hmeta12, hby12⟩ := hex2
    have hex3 : ∃ blk3, m3.blocks b = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
        (¬ S2 b → ∀ i, ¬ InMutRanges mr2 b i → blk3.bytes i = blk2.bytes i) := by
      by_cases htm2 : TouchesBlock mr2 b ∨ S2 b
      · exact hm23 b blk2 hb2 htm2 id
      · have hnot2 := not_or.mp htm2
        exact ⟨blk2, (hp23 b (by simp [hb2]) hnot2.1 hnot2.2 id).trans hb2, BlockMetaEq.refl blk2, fun _ _ _ => rfl⟩
    obtain ⟨blk3, hb3, hmeta23, hby23⟩ := hex3
    exact ⟨blk3, hb3, hmeta12.trans hmeta23, fun hns i hni =>
      (hby23 (fun h => hns (hs2 b h)) i (fun h => hni (hmr2 b i h))).trans
        (hby12 (fun h => hns (hs1 b h)) i (fun h => hni (hmr1 b i h)))⟩
  · intro b blk3 hn1 hb3
    cases hb2_opt : m2.blocks b with
    | some blk2 =>
      rcases ha12 b blk2 hn1 hb2_opt with ⟨hlo, hhi, hro2 | ⟨hf, _⟩⟩
      · by_cases htm2 : TouchesBlock mr2 b ∨ S2 b
        · obtain ⟨blk3', hb3', hmeta23, _⟩ := hm23 b blk2 hb2_opt htm2 id
          rw [hb3] at hb3'; cases hb3'
          exact ⟨hlo, Nat.lt_of_lt_of_le hhi hn23,
            Or.inl ⟨hmeta23.2.2.2.1.trans hro2.1, hmeta23.2.2.1.trans hro2.2⟩⟩
        · have hnot2 := not_or.mp htm2
          have heq23 := hp23 b (by simp [hb2_opt]) hnot2.1 hnot2.2 id
          rw [heq23, hb2_opt] at hb3; cases hb3
          exact ⟨hlo, Nat.lt_of_lt_of_le hhi hn23, Or.inl hro2⟩
      · exact False.elim hf
    | none =>
      rcases ha23 b blk3 hb2_opt hb3 with ⟨hlo2, hhi3, hro3 | ⟨hf, _⟩⟩
      · exact ⟨Nat.le_trans hn12 hlo2, hhi3, Or.inl hro3⟩
      · exact False.elim hf

theorem LocalEffect.trans_blocks_noAlloc {m1 m2 m3 : Mem} {os : OSState}
    {S1 S2 S : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os os [] S1 (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os [] S2 (fun _ => False) (fun _ => False))
    (hsub1 : ∀ b, S1 b → S b) (hsub2 : ∀ b, S2 b → S b) :
    LocalEffect m1 m3 os os [] S (fun _ => False) (fun _ => False) :=
  LocalEffect.trans_noAlloc h12 h23 (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ h => h) hsub1 hsub2

/-! ## 2. Byte-Exact Struct Framing (`readVal_eq_of_bytes_agree_dw`, `StBytesOutside`, `SymHeap1B`) -/

theorem readVal_eq_of_bytes_agree_dw {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId}
    {blk1 blk2 : Block} {off : Int64} {ty : CTy}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hsz : blk2.size = blk1.size) (hbase : blk2.baseAddr = blk1.baseAddr)
    (hbytes : ∀ i < sizeofTy tags ty,
      blk2.bytes (off.toInt.toNat + i) = blk1.bytes (off.toInt.toNat + i)) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hal_eq : ∀ al, Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := fun al => by
    simp [Mem.isAligned, hbase]
  have hrb : ∀ len, len ≤ sizeofTy tags ty →
      m2.readBytes b off len = m1.readBytes b off len := by
    intro len hlen
    unfold Mem.readBytes
    rw [hb1, hb2]; dsimp only [bind, Option.bind]
    rw [show Mem.inBounds blk2 off len = Mem.inBounds blk1 off len by simp [Mem.inBounds, hsz]]
    cases hin : Mem.inBounds blk1 off len with
    | false => rfl
    | true =>
      simp only [guard_true, pure, Pure.pure, Option.some.injEq]
      exact List.map_congr_left fun i hi => hbytes i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlen)
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | ptr _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | array _ _ => rfl
  | enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | fnPtr _ _ _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | bitField base w sh =>
    have hle : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hle]
  | vaList =>
    have hle : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have h24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [h24, bind, Option.bind]; rw [hrb 24 hle]
  | bool =>
    have hle : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hle]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hle : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb1, hb2, hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hle]
  | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

/-- Byte-level preservation of block `b` outside the byte spans of `written` fields in `schema`. -/
def StBytesOutside (mInit m : Mem) (b : BlockId) (off : Int64)
    (schema : StructSchema) (written : List String) : Prop :=
  ∀ blk0 blk, mInit.blocks b = some blk0 → m.blocks b = some blk →
    BlockMetaEq blk0 blk ∧
    ∀ idx, (∀ f ∈ schema.fields, f.name ∈ written →
      ¬ (off.toInt.toNat + f.off ≤ idx ∧ idx < off.toInt.toNat + f.off + f.sz)) →
      blk.bytes idx = blk0.bytes idx

theorem StBytesOutside.refl (m : Mem) (b : BlockId) (off : Int64) (schema : StructSchema) :
    StBytesOutside m m b off schema [] := by
  intro blk0 blk hb0 hb
  rw [hb0] at hb; cases hb
  exact ⟨BlockMetaEq.refl blk0, fun _ _ => rfl⟩

theorem StBytesOutside.of_blocks_eq {mInit m m' : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {written : List String}
    (heq : m'.blocks b = m.blocks b)
    (h : StBytesOutside mInit m b off schema written) :
    StBytesOutside mInit m' b off schema written :=
  fun blk0 blk hb0 hb' => h blk0 blk hb0 (heq ▸ hb')

theorem StBytesOutside.trans {m1 m2 m3 : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {w1 w2 : List String}
    (hb2_some : ∃ blk2, m2.blocks b = some blk2)
    (h12 : StBytesOutside m1 m2 b off schema w1)
    (h23 : StBytesOutside m2 m3 b off schema w2) :
    StBytesOutside m1 m3 b off schema (w1 ++ w2) := by
  obtain ⟨blk2, hmb2⟩ := hb2_some
  intro blk1 blk3 hb1 hb3
  obtain ⟨hm12, hby12⟩ := h12 blk1 blk2 hb1 hmb2
  obtain ⟨hm23, hby23⟩ := h23 blk2 blk3 hmb2 hb3
  refine ⟨hm12.trans hm23, fun idx hout => ?_⟩
  have hout2 : ∀ f ∈ schema.fields, f.name ∈ w2 →
      ¬ (off.toInt.toNat + f.off ≤ idx ∧ idx < off.toInt.toNat + f.off + f.sz) :=
    fun f hf hmem => hout f hf (List.mem_append_right _ hmem)
  have hout1 : ∀ f ∈ schema.fields, f.name ∈ w1 →
      ¬ (off.toInt.toNat + f.off ≤ idx ∧ idx < off.toInt.toNat + f.off + f.sz) :=
    fun f hf hmem => hout f hf (List.mem_append_left _ hmem)
  exact (hby23 idx hout2).trans (hby12 idx hout1)

theorem StBytesOutside.readVal_disjoint_zero {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
    {blk0 blk : Block} {schema : StructSchema} {written : List String} {offN : Nat} {ty : CTy}
    (hb0 : mInit.blocks b = some blk0) (hb : m.blocks b = some blk)
    (hout : StBytesOutside mInit m b 0 schema written)
    (hlt63 : offN < 2 ^ 63)
    (hdisj : ∀ f ∈ schema.fields, f.name ∈ written →
      offN + sizeofTy tags ty ≤ f.off ∨ f.off + f.sz ≤ offN) :
    Sem.readVal tags m b (Int64.ofNat offN) ty =
      Sem.readVal tags mInit b (Int64.ofNat offN) ty := by
  obtain ⟨hmeta, hbytes⟩ := hout blk0 blk hb0 hb
  have hnat : (Int64.ofNat offN).toInt.toNat = offN := by
    rw [int64_ofNat_toInt_dw hlt63, Int.toNat_natCast]
  refine readVal_eq_of_bytes_agree_dw hb0 hb hmeta.1 hmeta.2.2.2.2 fun i hi => ?_
  rw [hnat]
  refine hbytes (offN + i) fun f hf hmem => ?_
  have hd := hdisj f hf hmem
  rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add]
  omega

/-- Bundled `SymHeap1` + `StBytesOutside` preserving both `StructAt` field cache and raw bytes
outside `written`. -/
structure SymHeap1B (tags : TypeEnv) (mInit : Mem) (osInit : OSState)
    (m : Mem) (os : OSState)
    (b : BlockId) (off : Int64) (schema : StructSchema)
    (vals : FieldVals) (written : List String) : Prop where
  sh : SymHeap1 tags mInit osInit m os b off schema vals written (fun _ => False)
  bytesOut : StBytesOutside mInit m b off schema written

theorem SymHeap1B.init {tags : TypeEnv} {m : Mem} {os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema} {vals : FieldVals}
    (hs : StructAt tags m b off schema true vals) :
    SymHeap1B tags m os m os b off schema vals [] :=
  ⟨SymHeap1.init hs, StBytesOutside.refl m b off schema⟩

theorem SymHeap1B.step_writeField {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String}
    {fld : String} {fd : FieldDesc} {cv : Val}
    (shb : SymHeap1B tags mInit osInit m os b off schema vals written)
    (hf : schema.field? fld = some fd)
    (hs' : StructAt tags m' b off schema true (vals.set fld cv))
    (hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz)) :
    SymHeap1B tags mInit osInit m' os b off schema (vals.set fld cv) (fld :: written) := by
  obtain ⟨_, hname_fd⟩ := StructSchema.field?_mem hf
  rcases shb.sh.sAt.blk_some with ⟨blk, hblk⟩
  refine ⟨shb.sh.step_writeField hf hs' hmut, fun blk0 blk' hb0 hb' => ?_⟩
  obtain ⟨hmeta0, hbytes0⟩ := shb.bytesOut blk0 blk hb0 hblk
  obtain ⟨blk'2, hb'2, hmeta1, hbytes1⟩ := hmut.2.2 blk hblk
  rw [hb'] at hb'2; cases hb'2
  refine ⟨hmeta0.trans hmeta1, fun idx hout => ?_⟩
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  have hnot_cur : ¬ (off.toInt.toNat + fd.off ≤ idx ∧ idx < off.toInt.toNat + fd.off + fd.sz) :=
    hout fd hmem_fd (by rw [hname_fd]; exact .head _)
  have hout_prev : ∀ f ∈ schema.fields, f.name ∈ written →
      ¬ (off.toInt.toNat + f.off ≤ idx ∧ idx < off.toInt.toNat + f.off + f.sz) :=
    fun f hf_m hmem_w => hout f hf_m (.tail _ hmem_w)
  exact (hbytes1 idx (by omega)).trans (hbytes0 idx hout_prev)

theorem SymHeap1B.vc_assign_eq
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (shb : SymHeap1B prog.tags mInit osInit s.mem s.os b off schema vals written)
    (fld : String)
    (hf : schema.field? fld = some fd := by deflate_schema_field_tac)
    (htyeq : fd.ty = fty := by rfl)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off) := by
      simp only [bv_toInt_zero, Int.zero_add]; rfl)
    (hnc : fd.ty.isConst = false := by decide)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt := by
      first
      | symheap_mh_tac
      | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp
         rcases _hp with rfl; right; decide))
    (hcast : vcPureCast? fd.ty rval = some cv := by
      simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
        IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rfl)
    (ht : ValScalarTyped fd.ty cv := by
      simp only [ValScalarTyped, CTy.unqual]
      first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
    (hk : ∀ m',
      SymHeap1B prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K := by
  subst htyeq
  refine shb.sh.sAt.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  exact ⟨ht, fun m' _ hs' hmut => hk m' (shb.step_writeField hf hs' hmut)⟩

theorem SymHeap1B.vc_assign_compound
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (shb : SymHeap1B prog.tags mInit osInit s.mem s.os b off schema vals written)
    (fld : String)
    (hbop : Sem.assignOpToBin? op = some bop := by rfl)
    (hf : schema.field? fld = some fd := by deflate_schema_field_tac)
    (htyeq : fd.ty = fty := by rfl)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off) := by
      simp only [bv_toInt_zero, Int.zero_add]; rfl)
    (hnc : fd.ty.isConst = false := by decide)
    (hv : vals fld = some oldV := by vc_field_vals_tac)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt := by
      first
      | symheap_mh_tac
      | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp
         rcases _hp with rfl; right; decide))
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap1B prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K := by
  subst htyeq
  refine shb.sh.sAt.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' (shb.step_writeField hf hs' hmut)⟩)

theorem _root_.VCGen.SymHeap1.vc_assign_compound
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed)
    (fld : String)
    (hbop : Sem.assignOpToBin? op = some bop := by rfl)
    (hf : schema.field? fld = some fd := by deflate_schema_field_tac)
    (htyeq : fd.ty = fty := by rfl)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off) := by
      simp only [bv_toInt_zero, Int.zero_add]; rfl)
    (hnc : fd.ty.isConst = false := by decide)
    (hv : vals fld = some oldV := by vc_field_vals_tac)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt := by
      first
      | symheap_mh_tac
      | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp
         rcases _hp with rfl; right; decide))
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) freed →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K := by
  subst htyeq
  refine sh.sAt.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' (sh.step_writeField hf hs' hmut)⟩)

macro "shb_lhs " shb:ident : tactic => `(tactic| (
  have _sh := ($shb).sh
  symheap_write
  clear _sh))

macro "shb_read " shb:ident : tactic => `(tactic| (
  have _sh := ($shb).sh
  symheap_read
  clear _sh))

macro "shb_finish " shb:ident " , " fld:term : tactic => `(tactic| (
  refine SymHeap1B.vc_assign_eq $shb $fld ?_
  clear $shb
  intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

/-! ## 3. Pure Invariant Assembly for `lm_init` -/

theorem wsize_bounds_of_pow {wsize wbits : Nat}
    (hw9 : 9 ≤ wbits) (hw15 : wbits ≤ 15) (hpow : wsize = 2 ^ wbits) :
    512 ≤ wsize ∧ wsize ≤ 32768 := by
  subst hpow
  have hc : wbits = 9 ∨ wbits = 10 ∨ wbits = 11 ∨ wbits = 12 ∨ wbits = 13 ∨ wbits = 14 ∨ wbits = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hsize_bounds_of_pow {hsize hbits : Nat}
    (hh8 : 8 ≤ hbits) (hh16 : hbits ≤ 16) (hpow : hsize = 2 ^ hbits) :
    256 ≤ hsize ∧ hsize ≤ 65536 := by
  subst hpow
  have hc : hbits = 8 ∨ hbits = 9 ∨ hbits = 10 ∨ hbits = 11 ∨ hbits = 12 ∨
      hbits = 13 ∨ hbits = 14 ∨ hbits = 15 ∨ hbits = 16 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def lmInitWrittenFields : List String :=
  ["window_size", "slid", "matches", "max_lazy_match", "good_match",
   "nice_match", "max_chain_length", "strstart", "block_start", "lookahead",
   "insert", "prev_length", "match_length", "match_available", "ins_h"]

theorem lmInit_written_outside_spans {f : FieldDesc}
    (hf : f ∈ internalStateSchema.fields) (hw : f.name ∈ lmInitWrittenFields) :
    (f.off = 104 ∧ f.sz = 8) ∨ (f.off = 128 ∧ f.sz = 4) ∨
    (152 ≤ f.off ∧ f.off + f.sz ≤ 212) ∨
    (5928 ≤ f.off ∧ f.off + f.sz ≤ 5936) ∨
    (f.off = 5960 ∧ f.sz = 4) := by
  have hf_eq := internalStateLayoutOK.field?_of_mem hf
  simp only [lmInitWrittenFields, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    · rw [h1] at hf_eq
      dsimp only [internalStateSchema, StructSchema.field?, List.find?, string_beq_eq_decide,
        String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hf_eq
      cases hf_eq; dsimp only; omega

private theorem lmInit_unchanged_and_bytes {prog : Prog} {m m' : Mem} {dw : DeflateWitness}
    {stblk0 stblk' : Block} {wList : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hstb0 : m.blocks dw.stBid = some stblk0)
    (hstb' : m'.blocks dw.stBid = some stblk')
    (hw_sub : ∀ k ∈ wList, k ∈ lmInitWrittenFields)
    (hbytes_st : StBytesOutside m m' dw.stBid 0 internalStateSchema wList) :
    (∀ fld, fld ∉ lmInitWrittenFields →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ (offN szN : Nat) (ty : CTy),
      sizeofTy prog.tags ty = szN → offN < 2 ^ 63 →
      (offN + szN ≤ 104 ∨ (112 ≤ offN ∧ offN + szN ≤ 128) ∨ (132 ≤ offN ∧ offN + szN ≤ 152) ∨
       (212 ≤ offN ∧ offN + szN ≤ 5928) ∨ (5936 ≤ offN ∧ offN + szN ≤ 5960)) →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat offN) ty =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat offN) ty) := by
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  refine ⟨fun fld hnw => ?_, fun offN szN ty hsz hlt63 hreg => ?_⟩
  · unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
    | none => rfl
    | some p =>
      rcases p with ⟨foff, fty⟩
      obtain ⟨fd0, hmem0, hnm0, hoff0, hty0⟩ := hcomp_d fld foff fty hfl
      subst hnm0; cases hoff0; cases hty0
      dsimp only [bind, Option.bind]
      obtain ⟨hsz0, _⟩ := hok_d.fieldSizesAligns fd0 hmem0
      obtain ⟨_, hle0, _, _⟩ := hok_d.fieldMeta hmem0
      have hsz_st : internalStateSchema.size = 5968 := rfl
      have hoff_eq : Int64.ofInt ((0 : Int64).toInt + fd0.off) = Int64.ofNat fd0.off := by
        rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
        exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 fd0.off)
      rw [hoff_eq]
      refine hbytes_st.readVal_disjoint_zero hstb0 hstb' (by omega) fun f2 hf2 hw2 => ?_
      have hne_nm : fd0.name ≠ f2.name := fun heq => hnw (heq ▸ hw_sub _ hw2)
      have hdisj := hok_d.pairwise_disjoint hmem0 hf2 hne_nm
      rw [hsz0]; omega
  · refine hbytes_st.readVal_disjoint_zero hstb0 hstb' hlt63 fun f hf hw => ?_
    have hsp := lmInit_written_outside_spans hf (hw_sub _ hw)
    rw [hsz]; omega

private theorem lmInit_assemble_rest {prog : Prog} {m m' : Mem} {dw : DeflateWitness} {hsize : Nat}
    (hhsize_f : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hbi_st : ∀ status biValid,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid →
      status < 113 → biValid < 8)
    (hgz_null : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      ∀ status, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status →
        status ∉ ([69, 73, 91, 103] : List Int))
    (hunch_fld : ∀ fld, fld ∉ lmInitWrittenFields →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hunch_nat : ∀ fld, fld ∉ lmInitWrittenFields →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hunch_int : ∀ fld, fld ∉ lmInitWrittenFields →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (rf_mlen : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "match_length" = some 2)
    (rf_ma : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (rf_lk : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (rf_ins : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (rf_matches : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some 0)
    (rf_bs : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some 0)
    (rf_ss : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some 0)
    (hhd_zero : ∀ i < hsize,
      Sem.readVal prog.tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) :
    DeflateStateRestExtra' prog.tags m' dw := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro st bv f1 f2
    rw [hunch_int "status" (by decide)] at f1
    rw [hunch_int "bi_valid" (by decide)] at f2
    exact hbi_st st bv f1 f2
  · intro f_gz st f_st
    rw [hunch_fld "gzhead" (by decide)] at f_gz
    rw [hunch_int "status" (by decide)] at f_st
    exact hgz_null f_gz st f_st
  · intro ml0 ma0 lk0 _ _ _ _ _ ins0 f_ml f_ma f_lk _ _ _ _ _ f_ins
    have hml0 : ml0 = 2 := Option.some.inj (f_ml.symm.trans rf_mlen); subst hml0
    have hma0 : ma0 = 0 := Option.some.inj (f_ma.symm.trans rf_ma); subst hma0
    have hlk0 : lk0 = 0 := Option.some.inj (f_lk.symm.trans rf_lk); subst hlk0
    have hins0 : ins0 = 0 := Option.some.inj (f_ins.symm.trans rf_ins); subst hins0
    exact ⟨fun h3 => by omega, fun h1 => by omega, fun _ => rfl⟩
  · refine ⟨fun _ mt hs _ _ _ _ f_mt f_hs _ _ _ => ?_, fun _ mt hs _ _ _ _ f_mt f_hs _ _ _ => ?_⟩
    · have hmt0 : mt = 0 := Option.some.inj (f_mt.symm.trans rf_matches); subst hmt0
      have hhs_f' : hs = hsize :=
        Option.some.inj (f_hs.symm.trans ((hunch_nat "hash_size" (by decide)).trans hhsize_f))
      subst hhs_f'
      exact ⟨fun _ i hi => ⟨0#16, hhd_zero i hi, Or.inl (by decide)⟩, fun ⟨_, h1⟩ => by omega⟩
    · have hmt0 : mt = 0 := Option.some.inj (f_mt.symm.trans rf_matches); subst hmt0
      have hhs_f' : hs = hsize :=
        Option.some.inj (f_hs.symm.trans ((hunch_nat "hash_size" (by decide)).trans hhsize_f))
      subst hhs_f'
      exact ⟨fun _ i hi => ⟨0#16, hhd_zero i hi, Or.inl (by decide)⟩, fun ⟨_, h1⟩ => by omega⟩
  · intro lk0 _ _ bs0 ss0 f_lk _ _ f_bs f_ss
    have hlk0 : lk0 = 0 := Option.some.inj (f_lk.symm.trans rf_lk); subst hlk0
    have hbs0 : bs0 = 0 := Option.some.inj (f_bs.symm.trans rf_bs); subst hbs0
    have hss0 : ss0 = 0 := Option.some.inj (f_ss.symm.trans rf_ss); subst hss0
    exact ⟨fun _ => ⟨rfl, Int.le_refl 0⟩, fun _ => ⟨rfl, rfl⟩⟩

private theorem lmInit_assemble_inv {prog : Prog} {gEnv : Env} {m m' : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {wsize hsize : Nat} {gl ml nl mc : BitVec 16} {vals' : FieldVals}
    (hready : DeflateLmInitReady' prog.tags gEnv m (.ptr sb soff) dw)
    (hwsize_f : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (hhsize_f : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hgl_le : gl.toNat ≤ 32) (hml_le : ml.toNat ≤ 258)
    (hnl_le : nl.toNat ≤ 258) (_hmc_le : mc.toNat ≤ 4096)
    (hsb_eq : m'.blocks sb = m.blocks sb)
    (hwin_eq : m'.blocks dw.winBid = m.blocks dw.winBid)
    (hprv_eq : m'.blocks dw.prevBid = m.blocks dw.prevBid)
    (hpbf_eq : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hhst' : HeapRwBlock m' dw.stBid 5968 8)
    (hs' : StructAt prog.tags m' dw.stBid 0 internalStateSchema true vals')
    (hunch_fld : ∀ fld, fld ∉ lmInitWrittenFields →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hval_outside : ∀ (offN szN : Nat) (ty : CTy),
      sizeofTy prog.tags ty = szN → offN < 2 ^ 63 →
      (offN + szN ≤ 104 ∨ (112 ≤ offN ∧ offN + szN ≤ 128) ∨ (132 ≤ offN ∧ offN + szN ≤ 152) ∨
       (212 ≤ offN ∧ offN + szN ≤ 5928) ∨ (5936 ≤ offN ∧ offN + szN ≤ 5960)) →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat offN) ty =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat offN) ty)
    (hvals_winsz : vals' "window_size" = some (.int .u64 (BitVec.ofNat 64 (2 * wsize))))
    (hvals_slid : vals' "slid" = some (.int .i32 0))
    (hvals_matches : vals' "matches" = some (.int .u32 0))
    (hvals_ml : vals' "max_lazy_match" = some (.int .u32 (BitVec.ofNat 32 ml.toNat)))
    (hvals_gm : vals' "good_match" = some (.int .u32 (BitVec.ofNat 32 gl.toNat)))
    (hvals_nm : vals' "nice_match" = some (.int .i32 (BitVec.ofNat 32 nl.toNat)))
    (hvals_mc : vals' "max_chain_length" = some (.int .u32 (BitVec.ofNat 32 mc.toNat)))
    (hvals_ss : vals' "strstart" = some (.int .u32 0))
    (hvals_bs : vals' "block_start" = some (.int .i64 0))
    (hvals_lk : vals' "lookahead" = some (.int .u32 0))
    (hvals_ins : vals' "insert" = some (.int .u32 0))
    (hvals_pl : vals' "prev_length" = some (.int .u32 2))
    (hvals_mlen : vals' "match_length" = some (.int .u32 2))
    (hvals_ma : vals' "match_available" = some (.int .i32 0))
    (hvals_insh : vals' "ins_h" = some (.int .u32 0))
    (hhd_zero : ∀ i < hsize,
      Sem.readVal prog.tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16))
    (hhd_meta : ∀ hblk, m.blocks dw.headBid = some hblk →
      ∃ hblk', m'.blocks dw.headBid = some hblk' ∧ BlockMetaEq hblk hblk') :
    DeflateStateInv' prog.tags gEnv m' (.ptr sb soff) dw := by
  have hunch_nat : ∀ fld, fld ∉ lmInitWrittenFields →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnw; unfold readNatField?; rw [hunch_fld fld hnw]
  have hunch_int : ∀ fld, fld ∉ lmInitWrittenFields →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnw; unfold readIntField?; rw [hunch_fld fld hnw]
  have hsz_u16 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int ..
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int ..
  have hsz_u8 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_int ..
  have hsz_ptr : ∀ t, sizeofTy prog.tags (.ptr t) = 8 := fun _ => sizeofTy_ptr ..
  rcases hready with ⟨⟨hnd, hscr, hop, hwrap, hgzhd, hsc, hwin_all, hpbuf_al,
    htr_meta, hlt_arr, hdt_arr, hblt_arr, hblc_arr, hdep_arr⟩,
    hadler, hgz_null, hbi_st, hwr_st, hpbuf_full, hdesc, hsym⟩
  rcases hwin_all with ⟨wbits, wsize0, wmask, winSz0, r_wb, r_ws, r_wm, r_wz0,
    hw9, hw15, hw_pow, hwm_eq, _hwz_or, r_win, hwin_rw, r_prv, hprv_rw, hprv_even, hprv_np,
    hhash_all, hpos_all⟩
  rcases hpos_all with ⟨_, _, prevMatch, _, _, matchStart, _, _, _, _, _, _, _, _, highWater, wblk0,
    _, _, r_pm, _, _, r_ms, _, _, _, _, _, _, _, _, r_hw, _, _, hhw_le, _, _, hm_wblk, hwbytes⟩
  have hws_eq : wsize0 = wsize := Option.some.inj (r_ws.symm.trans hwsize_f)
  rw [hws_eq] at hw_pow hwm_eq hwin_rw hprv_rw hprv_np hhw_le
  have hws_bounds := wsize_bounds_of_pow hw9 hw15 hw_pow
  rcases hhash_all with ⟨_insH0, hbits, hsize0, hmask, hshift, hblk0,
    _r_ih0, r_hb, r_hs, r_hm, r_hsh, hh8, hh16, hhs_pow, hhm_eq, hsh1, hsh_le, _hih_lt0,
    r_hd, hhb0, hhk0, hhp0, hhsz0, hhal0, hheven0⟩
  have hhs_eq : hsize0 = hsize := Option.some.inj (r_hs.symm.trans hhsize_f)
  rw [hhs_eq] at hhs_pow hhm_eq hhsz0
  have hhs_bounds := hsize_bounds_of_pow hh8 hh16 hhs_pow
  have hhs_pos : 0 < hsize := by omega
  obtain ⟨hblk', hhb', hhmeta⟩ := hhd_meta hblk0 hhb0
  have rf_winsz := hs'.readNatField?_u64 (n := 2 * wsize) (hf := by deflate_schema_field_tac) (hv := hvals_winsz) (hn := by simp; omega)
  have rf_insh := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_insh) (hn := rfl)
  have rf_bs := hs'.readIntField?_i64_dw (hf := by deflate_schema_field_tac) (hv := hvals_bs) (hz := rfl)
  have rf_mlen := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_mlen) (hn := rfl)
  have rf_ma := hs'.readIntField?_i32 (hf := by deflate_schema_field_tac) (hv := hvals_ma) (hz := rfl)
  have rf_ss := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_ss) (hn := rfl)
  have rf_lk := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_lk) (hn := rfl)
  have rf_pl := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_pl) (hn := rfl)
  have rf_mc := hs'.readNatField?_u32 (n := mc.toNat) (hf := by deflate_schema_field_tac) (hv := hvals_mc) (hn := by have := mc.isLt; simp; omega)
  have rf_ml := hs'.readNatField?_u32 (n := ml.toNat) (hf := by deflate_schema_field_tac) (hv := hvals_ml) (hn := by simp; omega)
  have rf_gm := hs'.readNatField?_u32 (n := gl.toNat) (hf := by deflate_schema_field_tac) (hv := hvals_gm) (hn := by simp; omega)
  have rf_nm := hs'.readIntField?_i32 (hf := by deflate_schema_field_tac) (hv := hvals_nm)
    (hz := by change (BitVec.ofNat 32 nl.toNat).toInt = (nl.toNat : Int); rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega))
  have rf_ins := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_ins) (hn := rfl)
  have rf_slid := hs'.readIntField?_i32 (hf := by deflate_schema_field_tac) (hv := hvals_slid) (hz := rfl)
  have rf_matches := hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_matches) (hn := rfl)
  have hsym' : DeflateSymTreeInv prog.tags m' dw := by
    rcases hsym with ⟨lb, sn, ol, sl, pblk, r_lb, r_sn, r_ol, r_sl, hm_pb, hol0, hsl0, hmod3, hdist_le, hfreq_l, hfreq_d, hfreq_bl⟩
    refine ⟨lb, sn, ol, sl, pblk, (hunch_nat "lit_bufsize" (by decide)).trans r_lb,
      (hunch_nat "sym_next" (by decide)).trans r_sn, (hunch_nat "opt_len" (by decide)).trans r_ol,
      (hunch_nat "static_len" (by decide)).trans r_sl, hpbf_eq ▸ hm_pb, hol0, hsl0, hmod3, hdist_le,
      fun i hi => ?_, fun d hd => ?_, fun j hj => ?_⟩
    · rw [hval_outside (212 + 4 * i) 2 (.int .u16) hsz_u16 (by omega) (by omega)]; exact hfreq_l i hi
    · rw [hval_outside (2504 + 4 * d) 2 (.int .u16) hsz_u16 (by omega) (by omega)]; exact hfreq_d d hd
    · rw [hval_outside (2748 + 4 * j) 2 (.int .u16) hsz_u16 (by omega) (by omega)]; exact hfreq_bl j hj
  rcases hscr with ⟨hs_st, hs_za, hs_zf, _, hs_strm, status0, hs_status, hs_stmem⟩
  rcases hwrap with ⟨wrap0, r_wrap, hw_lo, hw_hi⟩
  rcases hgzhd with ⟨gzhd0, r_gzhd, hgz_or⟩
  rcases hsc with ⟨gzidx, method, lastFlush, level, strategy, r_gzi, r_meth, hm8, r_lf, r_lvl, hl0, hl9, r_str, hs0, hs4⟩
  rcases hpbuf_al with ⟨litBuf0, pbufSize0, symEnd0, _, pblk0, r_lb0, r_pbs0, _, _, r_se0, _, hlb128, hlb32k, hpbs_eq, hse_eq, hm_pblk0, hpk0, hpp0, hpbsz0, hpal0⟩
  rcases hpbuf_full with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, biBuf, biValid, biUsed, pblk1,
    r_lb, r_pbs, r_pb, r_po, r_pend, r_sb, r_sn, r_se, r_ol, r_sl, r_bb, r_bv, r_bu,
    hpo_le, hbv0, hbv16, hsn_le, hp0_po, hbv8_po, hbv16_p, hbv8_p, hm_pblk1, hpbytes1, hpbytes2⟩
  have hlb_eq : litBuf0 = litBuf := Option.some.inj (r_lb0.symm.trans r_lb)
  have hpbs_e : pbufSize0 = pbufSize := Option.some.inj (r_pbs0.symm.trans r_pbs)
  have hse_e : symEnd0 = symEnd := Option.some.inj (r_se0.symm.trans r_se)
  rw [hlb_eq] at hlb128 hlb32k hpbs_eq hse_eq
  rw [hpbs_e] at hpbs_eq hpbsz0
  rw [hse_e] at hse_eq
  rw [hm_pblk1] at hm_pblk0; injection hm_pblk0 with hpblk_eq; subst hpblk_eq
  refine ⟨⟨hnd, hhst',
    (readField?_congr_block prog.tags hsb_eq).trans hs_st,
    (readField?_congr_block prog.tags hsb_eq).trans hs_za,
    (readField?_congr_block prog.tags hsb_eq).trans hs_zf,
    by simpa [readField?_congr_block prog.tags hsb_eq] using hop,
    by simpa [readNatField?_congr_block prog.tags hsb_eq] using hadler,
    (hunch_fld "strm" (by decide)).trans hs_strm,
    ⟨status0, (hunch_int "status" (by decide)).trans hs_status, hs_stmem⟩,
    ⟨wrap0, (hunch_int "wrap" (by decide)).trans r_wrap, hw_lo, hw_hi,
      fun hneg => (hunch_int "status" (by decide)).trans (hwr_st wrap0 r_wrap hneg)⟩,
    ⟨gzhd0, (hunch_fld "gzhead" (by decide)).trans r_gzhd, hgz_or⟩,
    ⟨gzidx, method, lastFlush, level, strategy,
      (hunch_nat "gzindex" (by decide)).trans r_gzi,
      (hunch_nat "method" (by decide)).trans r_meth, hm8,
      (hunch_int "last_flush" (by decide)).trans r_lf,
      (hunch_int "level" (by decide)).trans r_lvl, hl0, hl9,
      (hunch_int "strategy" (by decide)).trans r_str, hs0, hs4⟩,
    ⟨wbits, wsize, wmask, 2 * wsize,
      (hunch_nat "w_bits" (by decide)).trans r_wb,
      (hunch_nat "w_size" (by decide)).trans hwsize_f,
      (hunch_nat "w_mask" (by decide)).trans r_wm,
      rf_winsz, hw9, hw15, hw_pow, hwm_eq, rfl,
      (hunch_fld "window" (by decide)).trans r_win, hwin_rw.congr_blocks hwin_eq,
      (hunch_fld "prev" (by decide)).trans r_prv, hprv_rw.congr_blocks hprv_eq,
      fun pblk hpb => hprv_even pblk (hprv_eq ▸ hpb), hprv_np.congr_block hprv_eq,
      ⟨0, hbits, hsize, hmask, hshift, hblk',
        rf_insh, (hunch_nat "hash_bits" (by decide)).trans r_hb,
        (hunch_nat "hash_size" (by decide)).trans hhsize_f,
        (hunch_nat "hash_mask" (by decide)).trans r_hm,
        (hunch_nat "hash_shift" (by decide)).trans r_hsh,
        hh8, hh16, hhs_pow, hhm_eq, hsh1, hsh_le, hhs_pos,
        (hunch_fld "head" (by decide)).trans r_hd,
        hhb', hhmeta.2.2.2.1.trans hhk0, hhmeta.2.2.1.trans hhp0,
        by rw [hhmeta.1]; exact hhsz0, by rw [hhmeta.2.1]; exact hhal0,
        by rw [hhmeta.2.2.2.2]; exact hheven0,
        fun i hi => ⟨0#16, hhd_zero i hi, by change 0 < 2 * wsize; omega⟩⟩,
      ⟨0, 2, prevMatch, 0, 0, matchStart, 0, 2, mc.toNat, ml.toNat, gl.toNat, (nl.toNat : Int),
        0, 0, highWater, wblk0,
        rf_bs, rf_mlen, (hunch_nat "prev_match" (by decide)).trans r_pm, rf_ma,
        rf_ss, (hunch_nat "match_start" (by decide)).trans r_ms, rf_lk, rf_pl,
        rf_mc, rf_ml, rf_gm, rf_nm, rf_ins, rf_slid,
        (hunch_nat "high_water" (by decide)).trans r_hw,
        Nat.zero_le 0, Nat.zero_le _, hhw_le, Nat.zero_le _, by decide, by decide,
        Or.inl rfl, fun h1 => by omega, by decide, by decide, Or.inl rfl,
        fun ⟨h1, _⟩ => by omega, hwin_eq ▸ hm_wblk, hwbytes⟩⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, 0, biBuf, biValid, biUsed, pblk1,
      (hunch_nat "lit_bufsize" (by decide)).trans r_lb, (hunch_nat "pending_buf_size" (by decide)).trans r_pbs,
      (hunch_fld "pending_buf" (by decide)).trans r_pb, (hunch_fld "pending_out" (by decide)).trans r_po,
      (hunch_nat "pending" (by decide)).trans r_pend, (hunch_fld "sym_buf" (by decide)).trans r_sb,
      (hunch_nat "sym_next" (by decide)).trans r_sn, (hunch_nat "sym_end" (by decide)).trans r_se,
      (hunch_nat "opt_len" (by decide)).trans r_ol, (hunch_nat "static_len" (by decide)).trans r_sl,
      rf_matches, (hunch_nat "bi_buf" (by decide)).trans r_bb,
      (hunch_int "bi_valid" (by decide)).trans r_bv, (hunch_int "bi_used" (by decide)).trans r_bu,
      hlb128, hlb32k, hpbs_eq, hse_eq, hsn_le, hpo_le, hbv0, hbv16,
      hp0_po, hbv8_po, hbv16_p, hbv8_p,
      hpbf_eq ▸ hm_pblk1, hpk0, hpp0, hpbsz0, hpal0, hpbytes1, hpbytes2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsym'⟩,
    lmInit_assemble_rest hhsize_f hbi_st hgz_null hunch_fld hunch_nat hunch_int
      rf_mlen rf_ma rf_lk rf_ins rf_matches rf_bs rf_ss hhd_zero⟩
  · rcases hdesc with ⟨b_sld, b_sdd, b_sbld, l1, l2, l3, v1, v2, v3, v4, v5, v6⟩
    exact ⟨b_sld, b_sdd, b_sbld, l1, l2, l3,
      (hval_outside 2904 8 _ (hsz_ptr _) (by decide) (by omega)).trans v1,
      (hval_outside 2920 8 _ (hsz_ptr _) (by decide) (by omega)).trans v2,
      (hval_outside 2928 8 _ (hsz_ptr _) (by decide) (by omega)).trans v3,
      (hval_outside 2944 8 _ (hsz_ptr _) (by decide) (by omega)).trans v4,
      (hval_outside 2952 8 _ (hsz_ptr _) (by decide) (by omega)).trans v5,
      (hval_outside 2968 8 _ (hsz_ptr _) (by decide) (by omega)).trans v6⟩
  · rcases htr_meta with ⟨lmc, dmc, blmc, hl, hm_, r1, r2, r3, r4, r5, b1, b2, b3, b4⟩
    exact ⟨lmc, dmc, blmc, hl, hm_,
      (hval_outside 2912 4 (.int .i32) hsz_i32 (by decide) (by omega)).trans r1,
      (hval_outside 2936 4 (.int .i32) hsz_i32 (by decide) (by omega)).trans r2,
      (hval_outside 2960 4 (.int .i32) hsz_i32 (by decide) (by omega)).trans r3,
      (hunch_int "heap_len" (by decide)).trans r4,
      (hunch_int "heap_max" (by decide)).trans r5, b1, b2, b3, b4⟩
  · intro i hi
    rw [hval_outside (212 + 4 * i) 2 (.int .u16) hsz_u16 (by omega) (by omega),
        hval_outside (212 + 4 * i + 2) 2 (.int .u16) hsz_u16 (by omega) (by omega)]
    exact hlt_arr i hi
  · intro i hi
    rw [hval_outside (2504 + 4 * i) 2 (.int .u16) hsz_u16 (by omega) (by omega),
        hval_outside (2504 + 4 * i + 2) 2 (.int .u16) hsz_u16 (by omega) (by omega)]
    exact hdt_arr i hi
  · intro i hi
    rw [hval_outside (2748 + 4 * i) 2 (.int .u16) hsz_u16 (by omega) (by omega),
        hval_outside (2748 + 4 * i + 2) 2 (.int .u16) hsz_u16 (by omega) (by omega)]
    exact hblt_arr i hi
  · intro i hi
    rw [hval_outside (2976 + 2 * i) 2 (.int .u16) hsz_u16 (by omega) (by omega)]
    exact hblc_arr i hi
  · intro i hi
    rw [hval_outside (5308 + i) 1 (.int .u8) hsz_u8 (by omega) (by omega)]
    exact hdep_arr i hi
  · intro _ mt _ hs ss _ _ f_mt _ f_hs f_ss _
    have hmt0 : mt = 0 := Option.some.inj (f_mt.symm.trans rf_matches); subst hmt0
    have hss0 : ss = 0 := Option.some.inj (f_ss.symm.trans rf_ss); subst hss0
    have hhs_f' : hs = hsize :=
      Option.some.inj (f_hs.symm.trans ((hunch_nat "hash_size" (by decide)).trans hhsize_f))
    subst hhs_f'
    exact ⟨fun _ => validPrevChain_zero_of_all_zero hhd_zero,
      fun ⟨_, h1⟩ => by omega⟩

theorem lmInit_assemble_post {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {wsize hsize : Nat} {gl ml nl mc : BitVec 16} {vals' : FieldVals} {wList : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hready : DeflateLmInitReady' prog.tags gEnv m (.ptr sb soff) dw)
    (hsb_not : sb ∉ dw.ownedList)
    (hwsize_f : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (hhsize_f : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hgl_le : gl.toNat ≤ 32) (hml_le : ml.toNat ≤ 258)
    (hnl_le : nl.toNat ≤ 258) (hmc_le : mc.toNat ≤ 4096)
    (heff : LocalEffect m m' os os [] (fun b => b = dw.stBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False))
    (hs' : StructAt prog.tags m' dw.stBid 0 internalStateSchema true vals')
    (hw_sub : ∀ k ∈ wList, k ∈ lmInitWrittenFields)
    (hbytes_st : StBytesOutside m m' dw.stBid 0 internalStateSchema wList)
    (hvals_winsz : vals' "window_size" = some (.int .u64 (BitVec.ofNat 64 (2 * wsize))))
    (hvals_slid : vals' "slid" = some (.int .i32 0))
    (hvals_matches : vals' "matches" = some (.int .u32 0))
    (hvals_ml : vals' "max_lazy_match" = some (.int .u32 (BitVec.ofNat 32 ml.toNat)))
    (hvals_gm : vals' "good_match" = some (.int .u32 (BitVec.ofNat 32 gl.toNat)))
    (hvals_nm : vals' "nice_match" = some (.int .i32 (BitVec.ofNat 32 nl.toNat)))
    (hvals_mc : vals' "max_chain_length" = some (.int .u32 (BitVec.ofNat 32 mc.toNat)))
    (hvals_ss : vals' "strstart" = some (.int .u32 0))
    (hvals_bs : vals' "block_start" = some (.int .i64 0))
    (hvals_lk : vals' "lookahead" = some (.int .u32 0))
    (hvals_ins : vals' "insert" = some (.int .u32 0))
    (hvals_pl : vals' "prev_length" = some (.int .u32 2))
    (hvals_mlen : vals' "match_length" = some (.int .u32 2))
    (hvals_ma : vals' "match_available" = some (.int .i32 0))
    (hvals_insh : vals' "ins_h" = some (.int .u32 0))
    (hhd_zero : ∀ i < hsize,
      Sem.readVal prog.tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16))
    (hhd_meta : ∀ hblk, m.blocks dw.headBid = some hblk →
      ∃ hblk', m'.blocks dw.headBid = some hblk' ∧ BlockMetaEq hblk hblk') :
    FrozenLmInitPost' prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m' os := by
  rcases hready.1.2.1.2.2.2.1 with ⟨stblk0, hstb0, hstk0, hstp0, hstsz0, hstal0⟩
  rcases hs'.blk_some with ⟨stblk', hstb'⟩
  obtain ⟨hst_meta, _⟩ := hbytes_st stblk0 stblk' hstb0 hstb'
  obtain ⟨hunch_fld, hval_outside⟩ := lmInit_unchanged_and_bytes h hstb0 hstb' hw_sub hbytes_st
  have halloc := hready.1
  obtain ⟨hblk0, hhb0, hhk0, hhp0⟩ := halloc.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  have r_hd : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0) := by
    rcases halloc.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩
    rcases hh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_hd0, _⟩
    exact r_hd0
  have hsb_some : (m.blocks sb).isSome = true := by
    obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h halloc.2.1.1; simp [hsblk]
  have hsb_eq : m'.blocks sb = m.blocks sb :=
    heff.2.2.1 sb hsb_some (touchesBlock_nil sb)
      (by rintro (rfl | rfl) <;> exact hsb_not (by simp [DeflateWitness.ownedList])) id
  have hnd_list : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := halloc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_list
  rcases hnd_list with ⟨⟨hne_sw, hne_sp, _, hne_sb2⟩, ⟨_, hne_wh, _⟩, ⟨hne_ph, _⟩, hne_hb, _⟩
  have hwin_eq : m'.blocks dw.winBid = m.blocks dw.winBid := by
    obtain ⟨blk, hb, _⟩ := halloc.owned_heap dw.winBid (by simp [DeflateWitness.ownedList])
    exact heff.2.2.1 dw.winBid (by simp [hb]) (touchesBlock_nil _)
      (by rintro (heq | heq); exact hne_sw heq.symm; exact hne_wh heq) id
  have hprv_eq : m'.blocks dw.prevBid = m.blocks dw.prevBid := by
    obtain ⟨blk, hb, _⟩ := halloc.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
    exact heff.2.2.1 dw.prevBid (by simp [hb]) (touchesBlock_nil _)
      (by rintro (heq | heq); exact hne_sp heq.symm; exact hne_ph heq) id
  have hpbf_eq : m'.blocks dw.pbufBid = m.blocks dw.pbufBid := by
    obtain ⟨blk, hb, _⟩ := halloc.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact heff.2.2.1 dw.pbufBid (by simp [hb]) (touchesBlock_nil _)
      (by rintro (heq | heq); exact hne_sb2 heq.symm; exact hne_hb heq.symm) id
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := by
    refine LocalEffect.to_libGlobalsOk hlib heff (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rintro (rfl | rfl)
    · obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
      have hro0 := hlib.2.1.1 dw.stBid blk0 hblk0 hne
      have hm_b := (hlib.2.2.roGlobals dw.stBid hm0x hne).trans hblk0
      rw [hm_b] at hstb0; cases hstb0; rw [hstp0] at hro0; cases hro0.1
    · obtain ⟨blk0, hblk_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro0 := hlib.2.1.1 dw.headBid blk0 hblk_g hne
      have hm_b := (hlib.2.2.roGlobals dw.headBid hm0x hne).trans hblk_g
      rw [hm_b] at hhb0; cases hhb0; rw [hhp0] at hro0; cases hro0.1
  have hhst' : HeapRwBlock m' dw.stBid 5968 8 :=
    ⟨stblk', hstb', hst_meta.2.2.2.1.trans hstk0, hst_meta.2.2.1.trans hstp0,
      by rw [hst_meta.1]; exact hstsz0, by rw [hst_meta.2.1]; exact hstal0⟩
  have hinv' := lmInit_assemble_inv hready hwsize_f hhsize_f hgl_le hml_le hnl_le hmc_le
    hsb_eq hwin_eq hprv_eq hpbf_eq hhst' hs' hunch_fld hval_outside
    hvals_winsz hvals_slid hvals_matches hvals_ml hvals_gm hvals_nm hvals_mc
    hvals_ss hvals_bs hvals_lk hvals_ins hvals_pl hvals_mlen hvals_ma hvals_insh
    hhd_zero hhd_meta
  refine ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, .ptr sb soff, dw, rfl, rfl, hready, hinv',
    fun fld hmem => hunch_fld fld (by
      intro hbad
      simp only [lmInitWrittenFields, List.mem_cons, List.not_mem_nil, or_false] at hmem hbad
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hmem),
    hs'.readIntField?_i32 (hf := by deflate_schema_field_tac) (hv := hvals_ma) (hz := rfl),
    hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_pl) (hn := rfl),
    hs'.readNatField?_u32 (hf := by deflate_schema_field_tac) (hv := hvals_mlen) (hn := rfl),
    LocalEffect.to_framePreserved heff (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    ⟨heff.1, fun b blk hb hk => by
      have hnm : ¬ (b = dw.stBid ∨ b = dw.headBid) := by
        rintro (rfl | rfl)
        · rw [hb] at hstb0; cases hstb0; rw [hk] at hstk0; cases hstk0
        · rw [hb] at hhb0; cases hhb0; rw [hk] at hhk0; cases hhk0
      have heq := heff.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff (fun _ hf => False.elim hf)⟩,
    dw, rfl, r_hd, heff⟩

/-! ## 4. Shared `memcpy`, `Readable` Advance, and Window-Byte Preservation Helpers -/

theorem DeflateWitness.unique_of_alloc {tags : TypeEnv} {m : Mem}
    {strm1 strm2 : Val} {dw1 dw2 : DeflateWitness}
    (hst : dw1.stBid = dw2.stBid)
    (h1 : DeflateAllocInv' tags m strm1 dw1)
    (h2 : DeflateAllocInv' tags m strm2 dw2) :
    dw1 = dw2 := by
  rcases h1 with ⟨_, _, _, _, _, _, hw1, hp1, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, hw2, hp2, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w1, _, r_p1, _, _, _, hh1, _⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w2, _, r_p2, _, _, _, hh2, _⟩
  rcases hh1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h1, _⟩
  rcases hh2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h2, _⟩
  rcases hp1 with ⟨_, _, _, _, _, _, _, r_b1, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, r_b2, _⟩
  rw [hst] at r_w1 r_p1 r_h1 r_b1
  have ew : dw1.winBid = dw2.winBid := by
    have e := r_w1.symm.trans r_w2; injection e with p; injection p with b _
  have ep : dw1.prevBid = dw2.prevBid := by
    have e := r_p1.symm.trans r_p2; injection e with p; injection p with b _
  have eh : dw1.headBid = dw2.headBid := by
    have e := r_h1.symm.trans r_h2; injection e with p; injection p with b _
  have eb : dw1.pbufBid = dw2.pbufBid := by
    have e := r_b1.symm.trans r_b2; injection e with p; injection p with b _
  cases dw1; cases dw2; dsimp only at hst ew ep eh eb; subst hst ew ep eh eb; rfl

theorem memcpy_pre_of_readable_writable {m : Mem} {os : OSState}
    {ib bb : BlockId} {ioff boff : Int64} {availIn lenN : Nat} {n : BitVec 64}
    (hread : Readable m (.ptr ib ioff) availIn)
    (hlen : lenN ≤ availIn)
    (hwrit : Writable m (.ptr bb boff) lenN)
    (hne : ib ≠ bb)
    (hn : n.toNat = lenN) :
    ∃ bytes bblk,
      m.blocks bb = some bblk ∧ bblk.perm = .rw ∧ Mem.inBounds bblk boff lenN = true ∧
      m.readBytes ib ioff n.toNat = some bytes ∧
      bytes.length = lenN ∧
      (∀ j < lenN, ∃ u : UInt8, bytes[j]? = some (.byte u)) ∧
      MemcpyPre m os [.ptr bb boff, .ptr ib ioff, .int .u64 n] := by
  rcases hread with ⟨_, _, iblk, hpi, hib, hin_i, hbytes_i⟩; cases hpi
  rcases hwrit with ⟨_, _, bblk, hpb, hbb, hbperm, hin_b⟩; cases hpb
  obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hin_i
  have hin_i' : Mem.inBounds iblk ioff n.toNat = true :=
    inBounds_iff.mpr ⟨hi0, by rw [hn]; omega⟩
  let bytes := (List.range n.toNat).map (fun i => iblk.bytes (ioff.toInt.toNat + i))
  have hrd : m.readBytes ib ioff n.toNat = some bytes := readBytes_of_bounds hib hin_i'
  have hlen_b : bytes.length = lenN := by simp [bytes, hn]
  have hconcr : ∀ j < lenN, ∃ u : UInt8, bytes[j]? = some (.byte u) := by
    intro j hj
    have hj' : j < n.toNat := by omega
    obtain ⟨u, hu⟩ := hbytes_i j (by omega)
    refine ⟨u, ?_⟩
    dsimp only [bytes]
    rw [List.getElem?_map, List.getElem?_range hj', Option.map_some, hu]
  have hdisj : Libc.ptrDisjointOrEq bb boff ib ioff n.toNat = true := by
    unfold Libc.ptrDisjointOrEq; simp [hne.symm]
  have hvw : Libc.validWritableRange m bb boff n.toNat = true := by
    rw [hn]; exact validWritableRange_iff.mpr ⟨bblk, hbb, hbperm, hin_b⟩
  exact ⟨bytes, bblk, hbb, hbperm, hin_b, hrd, hlen_b, hconcr,
    ⟨bb, ib, boff, ioff, n, bytes, rfl, hdisj, hrd, hvw⟩⟩

theorem memcpy_pre_of_readable_writable_sep {m : Mem} {os : OSState}
    {ib bb : BlockId} {ioff boff : Int64} {availIn lenN : Nat} {n : BitVec 64}
    (hread : Readable m (.ptr ib ioff) availIn)
    (hlen : lenN ≤ availIn)
    (hwrit : Writable m (.ptr bb boff) lenN)
    (hsep : SeparatedSlices (.ptr ib ioff) availIn (.ptr bb boff) lenN)
    (hn : n.toNat = lenN) :
    ∃ bytes bblk,
      m.blocks bb = some bblk ∧ bblk.perm = .rw ∧ Mem.inBounds bblk boff lenN = true ∧
      m.readBytes ib ioff n.toNat = some bytes ∧
      bytes.length = lenN ∧
      (∀ j < lenN, ∃ u : UInt8, bytes[j]? = some (.byte u)) ∧
      MemcpyPre m os [.ptr bb boff, .ptr ib ioff, .int .u64 n] := by
  rcases hread with ⟨_, _, iblk, hpi, hib, hin_i, hbytes_i⟩; cases hpi
  rcases hwrit with ⟨_, _, bblk, hpb, hbb, hbperm, hin_b⟩; cases hpb
  obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hin_i
  have hin_i' : Mem.inBounds iblk ioff n.toNat = true :=
    inBounds_iff.mpr ⟨hi0, by rw [hn]; omega⟩
  let bytes := (List.range n.toNat).map (fun i => iblk.bytes (ioff.toInt.toNat + i))
  have hrd : m.readBytes ib ioff n.toNat = some bytes := readBytes_of_bounds hib hin_i'
  have hlen_b : bytes.length = lenN := by simp [bytes, hn]
  have hconcr : ∀ j < lenN, ∃ u : UInt8, bytes[j]? = some (.byte u) := by
    intro j hj
    have hj' : j < n.toNat := by omega
    obtain ⟨u, hu⟩ := hbytes_i j (by omega)
    refine ⟨u, ?_⟩
    dsimp only [bytes]
    rw [List.getElem?_map, List.getElem?_range hj', Option.map_some, hu]
  have hdisj : Libc.ptrDisjointOrEq bb boff ib ioff n.toNat = true := by
    rw [hn]
    exact separatedSlices_ptrDisjointOrEq (separatedSlices_symm' (separatedSlices_mono_left hsep hlen))
  have hvw : Libc.validWritableRange m bb boff n.toNat = true := by
    rw [hn]; exact validWritableRange_iff.mpr ⟨bblk, hbb, hbperm, hin_b⟩
  exact ⟨bytes, bblk, hbb, hbperm, hin_b, hrd, hlen_b, hconcr,
    ⟨bb, ib, boff, ioff, n, bytes, rfl, hdisj, hrd, hvw⟩⟩

theorem memcpy_post_facts {m1 m2 : Mem} {bb : BlockId} {boff : Int64} {lenN : Nat}
    {bytes : List MemByte} {bblk bblk2 : Block}
    (hlen_b : bytes.length = lenN)
    (hconcr : ∀ j < lenN, ∃ u : UInt8, bytes[j]? = some (.byte u))
    (hb1 : m1.blocks bb = some bblk)
    (hin_b : Mem.inBounds bblk boff lenN = true)
    (hnext : m1.nextBlock ≤ m2.nextBlock)
    (hother : ∀ x, x ≠ bb → m2.blocks x = m1.blocks x)
    (hb2 : m2.blocks bb = some bblk2)
    (hwa : BlockWrittenAt bblk bblk2 boff bytes) :
    MemMutRange m1 m2 bb boff.toInt.toNat (boff.toInt.toNat + lenN) ∧
    Readable m2 (.ptr bb boff) lenN ∧
    (∀ hw, (∀ j < hw, ∃ u : UInt8, bblk.bytes j = .byte u) →
      ∀ j < hw, ∃ u : UInt8, bblk2.bytes j = .byte u) := by
  have hmut : MemMutRange m1 m2 bb boff.toInt.toNat (boff.toInt.toNat + lenN) := by
    refine ⟨hnext, hother, fun blk0 hb0 => ?_⟩
    rw [hb1] at hb0; cases hb0
    refine ⟨bblk2, hb2, hwa.1, fun idx hout => ?_⟩
    have hbw := hwa.2 idx
    rw [hlen_b] at hbw
    have hnr : ¬ (boff.toInt.toNat ≤ idx ∧ idx < boff.toInt.toNat + lenN) := by omega
    simp only [hnr, ↓reduceIte] at hbw
    exact hbw
  have hin2 : Mem.inBounds bblk2 boff lenN = true := hwa.inBounds.trans hin_b
  have hread2 : Readable m2 (.ptr bb boff) lenN := by
    refine ⟨bb, boff, bblk2, rfl, hb2, hin2, fun j hj => ?_⟩
    obtain ⟨u, hu⟩ := hconcr j hj
    have hbw := hwa.2 (boff.toInt.toNat + j)
    have hr : boff.toInt.toNat ≤ boff.toInt.toNat + j ∧
        boff.toInt.toNat + j < boff.toInt.toNat + bytes.length := by omega
    simp only [hr, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hu, Option.getD_some] at hbw
    exact ⟨u, hbw⟩
  refine ⟨hmut, hread2, fun hw hinit j hj => ?_⟩
  have hbw := hwa.2 j
  by_cases hr : boff.toInt.toNat ≤ j ∧ j < boff.toInt.toNat + bytes.length
  · obtain ⟨u, hu⟩ := hconcr (j - boff.toInt.toNat) (by omega)
    simp only [hr, and_self, ↓reduceIte, hu, Option.getD_some] at hbw
    exact ⟨u, hbw⟩
  · simp only [hr, ↓reduceIte] at hbw
    rw [hbw]; exact hinit j hj

theorem readable_advance {m m' : Mem} {ib : BlockId} {ioff : Int64} {availIn lenN : Nat}
    (hread : Readable m (.ptr ib ioff) availIn)
    (hlen : lenN ≤ availIn)
    (hib_eq : m'.blocks ib = m.blocks ib) :
    Readable m' (.ptr ib (Int64.ofInt (ioff.toInt + lenN))) (availIn - lenN) := by
  rcases hread with ⟨_, _, iblk, hpi, hib, hin, hbytes⟩; cases hpi
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlim := iblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff' : (Int64.ofInt (ioff.toInt + lenN)).toInt = ioff.toInt + lenN :=
    int64_ofInt_toInt (by omega) (by omega)
  have hnat' : (Int64.ofInt (ioff.toInt + lenN)).toInt.toNat = ioff.toInt.toNat + lenN := by
    rw [hoff']; omega
  refine ⟨ib, _, iblk, rfl, hib_eq.trans hib,
    inBounds_iff.mpr ⟨by omega, by rw [hnat']; omega⟩, fun j hj => ?_⟩
  rw [hnat', Nat.add_assoc]
  exact hbytes (lenN + j) (by omega)

theorem DeflateStateInvCore.preserve_win_and_adler {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hstrm :
      readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
      readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
      readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
      ∃ ad', readNatField? tags m2 strmPtr "z_stream_s" "adler" = some ad')
    (hwin : ∀ wblk, m1.blocks dw.winBid = some wblk →
      ∃ wblk', m2.blocks dw.winBid = some wblk' ∧ BlockMetaEq wblk wblk' ∧
        ∀ hw, (∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) →
          ∀ j < hw, ∃ u : UInt8, wblk'.bytes j = .byte u)
    (h : DeflateStateInvCore' tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore' tags gEnv m2 strmPtr dw := by
  rcases h with ⟨hnd, hhst, hs1, hs2, hs3, hop, _had, hstrm_f, hstat, hwrap, hgz, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨hnd, hhst.congr_blocks hst,
    hstrm.1.trans hs1, hstrm.2.1.trans hs2, hstrm.2.2.1.trans hs3,
    by simpa [hstrm.2.2.2.1] using hop, hstrm.2.2.2.2,
    (readField?_congr_block tags hst).trans hstrm_f,
    by simpa [readIntField?_congr_block tags hst] using hstat,
    by simpa [readIntField?_congr_block tags hst] using hwrap,
    by simpa [readField?_congr_block tags hst] using hgz,
    by simpa [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] using hsc,
    ?_, ?_,
    by simpa [readVal_eq_of_blocks_eq tags hst] using hdesc,
    by simpa [readVal_eq_of_blocks_eq tags hst, readIntField?_congr_block tags hst] using htr,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hlt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblc i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdep i hi,
    ?_, hsym.congr_blocks hst hpbf⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, ⟨wblk0, hwb0, hwk0, hwp0, hwsz0, hwal0⟩, r6, hpb, hpba, hpnp, hhash, hpos⟩
    obtain ⟨wblk', hwb', hwmeta, hwbytes'⟩ := hwin wblk0 hwb0
    refine ⟨wb, ws, wm, wz,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readNatField?_congr_block tags hst).trans r3,
      (readNatField?_congr_block tags hst).trans r4,
      b1, b2, b3, b4, b5,
      (readField?_congr_block tags hst).trans r5,
      ⟨wblk', hwb', hwmeta.2.2.2.1.trans hwk0, hwmeta.2.2.1.trans hwp0,
        by rw [hwmeta.1]; exact hwsz0, by rw [hwmeta.2.1]; exact hwal0⟩,
      (readField?_congr_block tags hst).trans r6, hpb.congr_blocks hprv,
      fun blk hb => hpba blk (hprv ▸ hb), hpnp.congr_block hprv, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      exact ⟨ih, hb, hs, hm, hsh, hblk,
        (readNatField?_congr_block tags hst).trans f1,
        (readNatField?_congr_block tags hst).trans f2,
        (readNatField?_congr_block tags hst).trans f3,
        (readNatField?_congr_block tags hst).trans f4,
        (readNatField?_congr_block tags hst).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (readField?_congr_block tags hst).trans f6, hhd ▸ hmb, k1, k2, k3, k4, k5,
        fun i hi => by simpa [readVal_eq_of_blocks_eq tags hhd] using hrd i hi⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      rw [hwb0] at hmwb1; cases hmwb1
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk',
        (readIntField?_congr_block tags hst).trans q1,
        (readNatField?_congr_block tags hst).trans q2,
        (readNatField?_congr_block tags hst).trans q3,
        (readIntField?_congr_block tags hst).trans q4,
        (readNatField?_congr_block tags hst).trans q5,
        (readNatField?_congr_block tags hst).trans q6,
        (readNatField?_congr_block tags hst).trans q7,
        (readNatField?_congr_block tags hst).trans q8,
        (readNatField?_congr_block tags hst).trans q9,
        (readNatField?_congr_block tags hst).trans q10,
        (readNatField?_congr_block tags hst).trans q11,
        (readIntField?_congr_block tags hst).trans q12,
        (readNatField?_congr_block tags hst).trans q13,
        (readIntField?_congr_block tags hst).trans q14,
        (readNatField?_congr_block tags hst).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb', hwbytes' p15 hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readField?_congr_block tags hst).trans r3,
      (readField?_congr_block tags hst).trans r4,
      (readNatField?_congr_block tags hst).trans r5,
      (readField?_congr_block tags hst).trans r6,
      (readNatField?_congr_block tags hst).trans r7,
      (readNatField?_congr_block tags hst).trans r8,
      (readNatField?_congr_block tags hst).trans r9,
      (readNatField?_congr_block tags hst).trans r10,
      (readNatField?_congr_block tags hst).trans r11,
      (readNatField?_congr_block tags hst).trans r12,
      (readIntField?_congr_block tags hst).trans r13,
      (readIntField?_congr_block tags hst).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · intro lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f4 f5 f6 f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩

/-! ## 5. Pure Postcondition Assembly for `read_buf` -/

theorem readBuf_zero_post {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {bufPtr nextIn : Val} {size : BitVec IntKind.u32.bits}
    {dw : DeflateWitness} {availIn : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hz : min availIn size.toNat = 0) :
    FrozenReadBufPost' prog gEnv m0 os0 m os [.ptr sb soff, bufPtr, .int .u32 size]
      (.int .u32 0) m os := by
  have heff := LocalEffect.refl m os
  refine ⟨⟨rfl, hlib, .ptr sb soff, bufPtr, size, sb, soff, dw, nextIn, nextIn, availIn, availIn, 0,
    rfl, rfl, hwin, hwin, id, id, fun _ _ => rfl, fun _ => rfl, r_ni, r_ai, r_ni, r_ai,
    rfl, hz.symm, (Nat.sub_zero availIn).symm, fun _ => rfl, fun hpos => absurd hpos (by decide),
    LocalEffect.to_preservesOutsideRange heff id id (fun _ hin => False.elim (inMutRanges_nil _ _ hin)),
    LocalEffect.to_framePreserved heff (fun _ _ _ => ⟨touchesBlock_nil _, id, id⟩) (fun _ _ _ => id),
    LocalEffect.to_stackPostPreserved heff (fun _ h => by rcases h with ⟨_, hm, _⟩ | hf; cases hm; cases hf),
    LocalEffect.to_noHeapLeak heff (fun _ hf => False.elim hf), id⟩,
    sb, soff, bufPtr, size, availIn, [], (fun _ => False), rfl, r_ai, heff,
    fun _ h => by rcases h with ⟨_, hm, _⟩ | hf; cases hm; cases hf⟩

theorem readBuf_pos_post {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb ib bb : BlockId} {soff ioff boff : Int64} {size r : BitVec IntKind.u32.bits}
    {dw : DeflateWitness} {availIn lenN ti' ad' : Nat}
    {vals' : FieldVals} {wS : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (hsb_not : sb ∉ dw.ownedList)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib ioff))
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hread_in : Readable m (.ptr ib ioff) availIn)
    (hwrit_buf : Writable m (.ptr bb boff) lenN)
    (hbb_disj : ¬ (bb = sb ∨ bb = dw.stBid ∨ bb = dw.prevBid ∨ bb = dw.headBid ∨ bb = dw.pbufBid))
    (hib_ne_sb : ib ≠ sb) (hsep_ib_bb : SeparatedSlices (.ptr ib ioff) availIn (.ptr bb boff) lenN)
    (hlen_eq : lenN = min availIn size.toNat) (hlen_pos : 0 < lenN) (hr_nat : r.toNat = lenN)
    (heff : LocalEffect m m' os os
      [(sb, soff.toInt.toNat, soff.toInt.toNat + 112),
       (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)]
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hs' : StructAt prog.tags m' sb soff zStreamSchema true vals')
    (hunch_s : ∀ f ∈ zStreamSchema.fields, f.name ∉ wS →
      Sem.readVal prog.tags m' sb (Int64.ofInt (soff.toInt + f.off)) f.ty =
        Sem.readVal prog.tags m sb (Int64.ofInt (soff.toInt + f.off)) f.ty)
    (hwS_sub : ∀ k ∈ wS, k ∈ (["avail_in", "adler", "next_in", "total_in"] : List String))
    (rf_ni' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" =
      some (.ptr ib (Int64.ofInt (ioff.toInt + lenN))))
    (rf_ai' : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some (availIn - lenN))
    (rf_ti' : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "total_in" = some ti')
    (rf_ad' : readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "adler" = some ad')
    (hread_buf' : Readable m' (.ptr bb boff) lenN)
    (hwin_bytes : ∀ wblk, m.blocks dw.winBid = some wblk →
      ∃ wblk', m'.blocks dw.winBid = some wblk' ∧ BlockMetaEq wblk wblk' ∧
        ∀ hw, (∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) →
          ∀ j < hw, ∃ u : UInt8, wblk'.bytes j = .byte u) :
    FrozenReadBufPost' prog gEnv m0 os0 m os
      [.ptr sb soff, .ptr bb boff, .int .u32 size] (.int .u32 r) m' os := by
  have hcomp_s := zStreamSchemaComplete_of_init h
  rcases htc with ⟨_, _, sblk0, hpeq, hsblk0, hsperm0, hsin0, _⟩; cases hpeq
  rcases hwrit_buf with ⟨_, _, bblk0, hpbuf, hbblk0, hbperm0, hbin0⟩; cases hpbuf
  have h0_soff : 0 ≤ soff.toInt := (inBounds_iff.mp hsin0).1
  have h0_boff : 0 ≤ boff.toInt := (inBounds_iff.mp hbin0).1
  have hne_sb_bb : sb ≠ bb := fun heq => hbb_disj (Or.inl heq.symm)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := by
    refine LocalEffect.to_libGlobalsOk hlib heff (fun x hm0x hne => ⟨?_, id, id⟩)
    rintro ⟨rg, hrg, hrx⟩
    obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hm_x := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> dsimp only at hrx <;> subst hrx
    · rw [hm_x] at hsblk0; cases hsblk0; rw [hsperm0] at hro0; cases hro0.1
    · rw [hm_x] at hbblk0; cases hbblk0; rw [hbperm0] at hro0; cases hro0.1
  have hunch_fld_s : ∀ fld, fld ∉ (["avail_in", "adler", "next_in", "total_in"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
    intro fld hnw
    unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") fld with
    | none => rfl
    | some p =>
      rcases p with ⟨foff, fty⟩
      obtain ⟨fd0, hmem0, hnm0, hoff0, hty0⟩ := hcomp_s fld foff fty hfl
      subst hnm0; cases hoff0; cases hty0
      dsimp only [bind, Option.bind]
      exact hunch_s fd0 hmem0 (fun hw => hnw (hwS_sub _ hw))
  have hblk_unt : ∀ x, (m.blocks x).isSome = true → x ≠ sb → x ≠ bb → m'.blocks x = m.blocks x := by
    intro x hsx h1 h2
    refine heff.2.2.1 x hsx ?_ id id
    rintro ⟨rg, hrg, hrx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> dsimp only at hrx
    · exact h1 hrx.symm
    · exact h2 hrx.symm
  have hst_eq : m'.blocks dw.stBid = m.blocks dw.stBid := by
    obtain ⟨blk, hb, _⟩ := hwin.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    exact hblk_unt dw.stBid (by simp [hb])
      (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList]))
      (fun e => hbb_disj (Or.inr (Or.inl e.symm)))
  have hprv_eq : m'.blocks dw.prevBid = m.blocks dw.prevBid := by
    obtain ⟨blk, hb, _⟩ := hwin.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
    exact hblk_unt dw.prevBid (by simp [hb])
      (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList]))
      (fun e => hbb_disj (Or.inr (Or.inr (Or.inl e.symm))))
  have hhd_eq : m'.blocks dw.headBid = m.blocks dw.headBid := by
    obtain ⟨blk, hb, _⟩ := hwin.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
    exact hblk_unt dw.headBid (by simp [hb])
      (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList]))
      (fun e => hbb_disj (Or.inr (Or.inr (Or.inr (Or.inl e.symm)))))
  have hpbf_eq : m'.blocks dw.pbufBid = m.blocks dw.pbufBid := by
    obtain ⟨blk, hb, _⟩ := hwin.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact hblk_unt dw.pbufBid (by simp [hb])
      (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList]))
      (fun e => hbb_disj (Or.inr (Or.inr (Or.inr (Or.inr e.symm)))))
  have hread_in' : Readable m' (.ptr ib ioff) availIn := by
    have hib_some : (m.blocks ib).isSome = true := by
      rcases hread_in with ⟨_, _, iblk, hpi, hib, _⟩; cases hpi; simp [hib]
    have hpres_bb_len : PreservesOutsideRange m m' bb boff lenN := by
      refine LocalEffect.to_preservesOutsideRange heff id id (fun i hin => ?_)
      rcases hin with ⟨rg, hrg, hrb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl <;> dsimp only at hrb hlo hhi
      · exact False.elim (hne_sb_bb hrb)
      · omega
    exact readable_of_preservesOutsideRange hread_in hpres_bb_len (fun hne => hblk_unt ib hib_some hib_ne_sb hne) hsep_ib_bb
  have hcore' : DeflateStateInvCore' prog.tags gEnv m' (.ptr sb soff) dw :=
    hwin.1.preserve_win_and_adler hst_eq hprv_eq hhd_eq hpbf_eq
      ⟨hunch_fld_s "state" (by decide), hunch_fld_s "zalloc" (by decide),
       hunch_fld_s "zfree" (by decide), hunch_fld_s "opaque" (by decide), ⟨ad', rf_ad'⟩⟩
      hwin_bytes
  have hwin' : DeflateWindowInv' prog.tags gEnv m' (.ptr sb soff) dw :=
    ⟨hcore', hwin.2.1.congr_block hst_eq, hwin.2.2.congr_blocks hst_eq hhd_eq hprv_eq⟩
  have hpres_sb : PreservesOutsideRange m m' sb soff 112 := by
    refine LocalEffect.to_preservesOutsideRange heff id id (fun i hin => ?_)
    rcases hin with ⟨rg, hrg, hrb, hlo, hhi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> dsimp only at hrb hlo hhi
    · omega
    · exact False.elim (hne_sb_bb hrb.symm)
  have hpres_bb : PreservesOutsideRange m m' bb boff r.toNat := by
    rw [hr_nat]
    refine LocalEffect.to_preservesOutsideRange heff id id (fun i hin => ?_)
    rcases hin with ⟨rg, hrg, hrb, hlo, hhi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> dsimp only at hrb hlo hhi
    · exact False.elim (hne_sb_bb hrb)
    · omega
  have hmut_sub : ∀ b, (TouchesBlock
      [(sb, soff.toInt.toNat, soff.toInt.toNat + 112),
       (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)] b ∨ False) →
      b = sb ∨ (r.toNat > 0 ∧ PtrBlock (.ptr bb boff) = some b) := by
    rintro b (⟨rg, hrg, hrb⟩ | hf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl <;> dsimp only at hrb
      · exact Or.inl hrb.symm
      · exact Or.inr ⟨by rw [hr_nat]; exact hlen_pos, by simp [PtrBlock, hrb]⟩
    · exact False.elim hf
  have _ := hs'
  refine ⟨⟨rfl, hlib', .ptr sb soff, .ptr bb boff, size, sb, soff, dw,
    .ptr ib ioff, .ptr ib (Int64.ofInt (ioff.toInt + lenN)), availIn, availIn - lenN, r,
    rfl, rfl, hwin, hwin',
    fun hsi => ⟨hcore', hwin'.2.1, hwin'.2.2, hsi.2.2.2.congr_block hst_eq⟩,
    fun ⟨_, ⟨tout, hto⟩, _, ⟨dt, hdt⟩⟩ =>
      ⟨⟨ti', rf_ti'⟩,
       ⟨tout, by unfold readNatField?; rw [hunch_fld_s "total_out" (by decide)]; exact hto⟩,
       ⟨ad', rf_ad'⟩,
       ⟨dt, by unfold readIntField?; rw [hunch_fld_s "data_type" (by decide)]; exact hdt⟩⟩,
    fun fld hmem => hunch_fld_s fld (by
      intro hbad; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hbad
      rcases hbad with rfl | rfl | rfl | rfl <;> simp at hmem),
    fun fld => readField?_congr_block prog.tags hst_eq,
    r_ni, r_ai, rf_ni', rf_ai',
    rfl, hr_nat.trans hlen_eq, by rw [hr_nat],
    fun hz => absurd (hz.symm.trans hr_nat) (by omega),
    fun _ => ⟨ib, ioff, bb, boff, rfl, rfl, by rw [hr_nat],
      Or.inr (readable_advance hread_in' (by rw [hlen_eq]; exact Nat.min_le_left _ _) rfl),
      by rw [hr_nat]; exact hread_buf', hpres_bb⟩,
    hpres_sb,
    LocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (hmut_sub b (Or.inl ht)), id, id⟩) (fun _ _ _ => id),
    LocalEffect.to_stackPostPreserved heff hmut_sub,
    LocalEffect.to_noHeapLeak heff (fun _ hf => False.elim hf), fun _ => ⟨ti', rf_ti'⟩⟩,
    sb, soff, .ptr bb boff, size, availIn,
    [(sb, soff.toInt.toNat, soff.toInt.toNat + 112),
     (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)],
    (fun _ => False), rfl, r_ai, heff,
    fun b htm => by rw [← hlen_eq, ← hr_nat]; exact hmut_sub b htm⟩

/-! ## 6. Shared `vcExprR` Combinators (`&&` Short-Circuit & `configuration_table`) -/

theorem vcExprR_logAnd_false_dw {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 mv1 mh1 =>
      ∃ P, vcTruthy v1 = some P ∧ ¬ P ∧ K (.int .i32 0) (.int .i32) s1 mv1 mh1) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logAnd l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 mv1 mh1 ⟨P, htr, hnp, hk⟩ => ?_) hl
  unfold vcBranch; rw [htr]
  exact ⟨fun hp => False.elim (hnp hp), fun _ => hk⟩

theorem vcExprR_logAnd_true_dw {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {l r : CExpr}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : vcExprR prog cfg contracts baseEnv s mv mh l fun v1 _ s1 _ _ =>
      s1 = s ∧ ∃ P, vcTruthy v1 = some P ∧ P)
    (hr : vcExprR prog cfg contracts baseEnv s [] [] r fun v2 _ s2 mv2 mh2 =>
      vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2)) :
    vcExprR prog cfg contracts baseEnv s mv mh (.logAnd l r) K := by
  unfold vcExprR
  refine vcExprR_mono (fun v1 _ s1 _ _ ⟨hs1, P, htr, hp⟩ => ?_) hl
  subst hs1; unfold vcBranch; rw [htr]
  exact ⟨fun _ => hr, fun hnp => False.elim (hnp hp)⟩

theorem vcExprR_config_table_u16 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b_ct : BlockId} {blk_ct : Block} {stBid : BlockId} {vals : FieldVals}
    {lvl : Int} {fld : String} {fd : FieldDesc} {bv : BitVec 16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : gEnv.lookup "configuration_table" = some (b_ct, configConstTy.array (some 10)))
    (hb_ct : s.mem.blocks b_ct = some blk_ct)
    (hsz_ct : blk_ct.size = 160)
    (hreg_ct : s.regs.lookup "configuration_table" = none)
    (hstk_ct : s.stack.lookup "configuration_table" = none)
    (hs_reg : s.regs.lookup "s" =
      some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hs_at : StructAt prog.tags s.mem stBid 0 internalStateSchema true vals)
    (hnmv_s : "s" ∉ mv)
    (hmh : mh = [])
    (hlvl_val : vals "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl)))
    (hlvl_lo : 0 ≤ lvl) (hlvl_hi : lvl ≤ 9)
    (hf : configSchema.field? fld = some fd)
    (hfty : fd.ty = .typedef "ush" (.int .u16))
    (hrv : Sem.readVal prog.tags s.mem b_ct (Int64.ofNat (16 * lvl.toNat + fd.off)) (.int .u16) =
      some (.int .u16 bv))
    (hk : K (.int .u16 bv) fd.ty.decay s mv []) :
    vcExprR prog cfg contracts gEnv s mv mh
      (.member (.index (.var "configuration_table") (.arrow (.var "s") "level")) fld) K := by
  subst hmh
  have hok_cfg := configLayoutOK_of_init h
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl_cfg : fieldLayout? prog.tags configConstTy fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual]
    have hu : configConstTy.unqual = configSchema.ty := rfl
    rw [hu, ← hname_fd]
    exact hok_cfg.fieldLayoutSome fd hmem_fd
  have hlvl_toInt : (BitVec.ofInt IntKind.i32.bits lvl).toInt = lvl := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd_ct : Sem.evalPtrAdd cfg prog.tags s.mem (.ptr b_ct 0) configConstTy lvl =
      some (.ptr b_ct (Int64.ofInt (16 * lvl))) := by
    have hsz16 : sizeofTy prog.tags configConstTy = 16 := by
      rw [← sizeofTy_unqual]; exact hok_cfg.sizeEq
    by_cases hkz : (lvl == 0 && cfg.allowAddZeroAny) = true
    · have hl0 : lvl = 0 := by
        have h1 := (Bool.and_eq_true _ _).mp hkz |>.1
        simpa using h1
      subst hl0; unfold Sem.evalPtrAdd; rw [hkz]; rfl
    · have hkz_f : (lvl == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
      have hmax16 : max (1 : Int) (16 : Nat) = 16 := by decide
      unfold Sem.evalPtrAdd
      simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb_ct, hsz16,
        show (0 : Int64).toInt = 0 from rfl, Int.zero_add, hmax16,
        bind, Option.bind, guard, Pure.pure]
      have hg : (0 ≤ lvl * 16 && lvl * 16 ≤ (blk_ct.size : Int)) = true := by
        rw [hsz_ct]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hg]; simp only [↓reduceIte, Option.some.injEq]
      rw [Int.mul_comm]
  have hoff_eq : Int64.ofInt ((Int64.ofInt (16 * lvl)).toInt + (fd.off : Int)) =
      Int64.ofNat (16 * lvl.toNat + fd.off) := by
    obtain ⟨_, hfd_le, _, _⟩ := hok_cfg.fieldMeta hmem_fd
    have hsz_c : configSchema.size = 16 := rfl
    have h1 : (Int64.ofInt (16 * lvl)).toInt = 16 * lvl := int64_ofInt_toInt (by omega) (by omega)
    rw [h1]
    have h2 : 16 * lvl + (fd.off : Int) = ((16 * lvl.toNat + fd.off : Nat) : Int) := by omega
    rw [h2]
    exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  have hrv_fd : Sem.readVal prog.tags s.mem b_ct (Int64.ofNat (16 * lvl.toNat + fd.off)) fd.ty =
      some (.int .u16 bv) := by
    rw [hfty]; simpa [Sem.readVal, CTy.unqual] using hrv
  unfold vcExprR vcExprL
  refine vcExprR_var_global_array hreg_ct hstk_ct hlu ?_
  refine vcExprR_arrow_var_structAt hs_reg (by decide) hnmv_s rfl rfl hs_at
    (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp) hlvl_val ?_
  simp only [CTy.unqual, Sem.valAsInt?, IntKind.signed, ↓reduceIte]
  rw [hlvl_toInt, hadd_ct]
  dsimp only
  rw [hfl_cfg]
  dsimp only
  rw [hoff_eq]
  rw [hfty] at hrv_fd hk ⊢
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy]
  rw [hrv_fd]
  dsimp only
  refine ⟨rfl, ⟨blk_ct, hb_ct⟩, ?_, hk⟩
  intro _ hp; cases hp

end Zlib.Proof
