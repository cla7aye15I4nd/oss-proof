import Zlib.Proof.Infback.Ctx
import Zlib.Proof.Inftrees.Stage3

/-!
# `Zlib.Proof.InfbackPrefixMath` — Pure & Memory Math for `PrefixCodeTable`

Provides:
1. Block-congruence and disjoint-mutation lemmas for `SubtableBitsPrefix`, `TableBitsPrefix`,
   and `PrefixCodeTable`.
2. Base cases: `tableBitsPrefix_of_root_one_used_two`, `prefixCodeTable_of_lenfix`, and
   `prefixCodeTable_of_distfix`.
3. Canonical Huffman slot-exactness (`SlotUnchanged`, `SubSlotExact`, `RootSlotExact`) and
   one-shot reductions to `SubtableBitsPrefix` and `TableBitsPrefix`.
4. Bit-buffer preservation lemmas (`root_pull_step`, `root_break_bits_lt8`, `sub_pull_step`,
   `sub_break_bits_lt8`) proving termination (`22 - bits`) and `bits < 8` after `DROPBITS`
   for every `for (;;)` Huffman decode loop in `inflateBack`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof
open Zlib.Proof.Math.Inftrees Zlib.Proof.InftreesStage3

/-! ## 1. Congruence, Disjoint Mutation, and Static Fixed Tables (`lenfix`, `distfix`) -/

theorem SubtableBitsPrefix.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {baseOff : Int64} {W : Nat}
    (heq : m2.blocks tb = m1.blocks tb)
    (h : SubtableBitsPrefix tags m1 tb baseOff W) :
    SubtableBitsPrefix tags m2 tb baseOff W := by
  intro i hi j hj bi bj hri hrj hmod
  rw [readVal_eq_of_blocks_eq tags heq] at hri hrj
  exact h i hi j hj bi bj hri hrj hmod

theorem TableBitsPrefix.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {p : Val} {root count : Nat} {b : BlockId}
    (hp : PtrBlock p = some b) (heq : m2.blocks b = m1.blocks b)
    (h : TableBitsPrefix tags m1 p root count) :
    TableBitsPrefix tags m2 p root count := by
  rcases h with ⟨tb, toff, rfl, hroot, hsub⟩
  simp only [PtrBlock, Option.some.injEq] at hp
  subst hp
  refine ⟨tb, toff, rfl, hroot.congr_block heq, fun r hr op bits val ho hb hv h16 h64 hne hle => ?_⟩
  rw [readVal_eq_of_blocks_eq tags heq] at ho hb hv
  exact (hsub r hr op bits val ho hb hv h16 h64 hne hle).congr_block heq

theorem PrefixCodeTable.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {p : Val} {root count : Nat} {isDist : Bool} {b : BlockId}
    (hp : PtrBlock p = some b) (heq : m2.blocks b = m1.blocks b)
    (h : PrefixCodeTable tags m1 p root count isDist) :
    PrefixCodeTable tags m2 p root count isDist :=
  ⟨CodeTableValid.congr_block hp heq h.1, TableBitsPrefix.congr_block hp heq h.2⟩

theorem PrefixCodeTable.roExt {tags : TypeEnv} {m1 m2 : Mem}
    {p : Val} {root count : Nat} {isDist : Bool}
    (hro : ROExt m1 m2) (h : PrefixCodeTable tags m1 p root count isDist) :
    PrefixCodeTable tags m2 p root count isDist := by
  rcases h.1 with ⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩
  exact PrefixCodeTable.congr_block rfl (hro.2.1 b (mem_lt_nextBlock hb))
    ⟨⟨h1, h2, h3, h4, b, off, blk, rfl, hb, hin, hal, hslots⟩, h.2⟩

theorem SubtableBitsPrefix.of_memMut_disj {tags : TypeEnv} {m1 m2 : Mem}
    {tb b2 : BlockId} {toff : Int64} {blk : Block} {cap baseIdx W lo hi : Nat}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 b2 lo hi)
    (hfit : baseIdx + 2 ^ W ≤ cap)
    (hdisj : tb ≠ b2 ∨ hi ≤ toff.toInt.toNat + 4 * baseIdx ∨
      toff.toInt.toNat + 4 * (baseIdx + 2 ^ W) ≤ lo)
    (h : SubtableBitsPrefix tags m1 tb (Int64.ofInt (toff.toInt + 4 * (baseIdx : Int))) W) :
    SubtableBitsPrefix tags m2 tb (Int64.ofInt (toff.toInt + 4 * (baseIdx : Int))) W := by
  rcases hdisj with hne | hdisj_tb
  · exact h.congr_block (hmut.2.1 tb hne)
  · by_cases heq_b : b2 = tb
    · subst heq_b
      have hbin := inBounds_iff.mp hin
      have htn : (toff.toInt.toNat : Int) = toff.toInt := Int.toNat_of_nonneg hbin.1
      have hpowW := Nat.two_pow_pos W
      have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      have hbase_toInt : (Int64.ofInt (toff.toInt + 4 * (baseIdx : Int))).toInt =
          toff.toInt + 4 * (baseIdx : Int) := int64_ofInt_toInt (by omega) (by omega)
      intro i hi_lt j hj_lt bi bj hri hrj hmod
      have hoi : (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (baseIdx : Int))).toInt + 4 * (i : Int) + 1)).toInt =
          toff.toInt + 4 * (baseIdx : Int) + 4 * (i : Int) + 1 := by
        rw [hbase_toInt]; exact int64_ofInt_toInt (by omega) (by omega)
      have hoj : (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (baseIdx : Int))).toInt + 4 * (j : Int) + 1)).toInt =
          toff.toInt + 4 * (baseIdx : Int) + 4 * (j : Int) + 1 := by
        rw [hbase_toInt]; exact int64_ofInt_toInt (by omega) (by omega)
      rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hoi]; omega)
        (by rw [hoi]; simp only [IntKind.bytes, IntKind.bits]; omega)
        (by rw [hoi]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hri
      rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hoj]; omega)
        (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)
        (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hrj
      exact h i hi_lt j hj_lt bi bj hri hrj hmod
    · exact h.congr_block (hmut.2.1 tb (Ne.symm heq_b))

theorem TableBitsPrefix.of_memMut_disj_bytes {tags : TypeEnv} {m1 m2 : Mem}
    {tb b2 : BlockId} {toff b2off : Int64} {blk : Block} {cap used b2len : Nat} {root : Nat}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 b2 b2off.toInt.toNat (b2off.toInt.toNat + b2len))
    (hdisj : DisjointByteRanges b2 b2off b2len tb toff (4 * cap))
    (hb2_0 : 0 ≤ b2off.toInt) (hused : used ≤ cap) (_h1r : 1 ≤ root)
    (hpow : 2 ^ root ≤ used)
    (h : TableBitsPrefix tags m1 (.ptr tb toff) root used) :
    TableBitsPrefix tags m2 (.ptr tb toff) root used := by
  have hbin := inBounds_iff.mp hin
  have htn : (toff.toInt.toNat : Int) = toff.toInt := Int.toNat_of_nonneg hbin.1
  have hb2n : (b2off.toInt.toNat : Int) = b2off.toInt := Int.toNat_of_nonneg hb2_0
  have hpowR := Nat.two_pow_pos root
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hdisj_sub : ∀ baseIdx W, baseIdx + 2 ^ W ≤ used →
      tb ≠ b2 ∨ b2off.toInt.toNat + b2len ≤ toff.toInt.toNat + 4 * baseIdx ∨
        toff.toInt.toNat + 4 * (baseIdx + 2 ^ W) ≤ b2off.toInt.toNat := by
    intro baseIdx W hfit
    rcases hdisj with hne | h1 | h2
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases h with ⟨tb', toff', hptr, hroot, hsubs⟩
  injection hptr with h1 h2; subst h1 h2
  have htoff0 : Int64.ofInt (toff.toInt + 4 * (0 : Int)) = toff := by
    simp [Int64.ofInt_toInt]
  have hroot' : SubtableBitsPrefix tags m2 tb toff root := by
    rw [← htoff0] at hroot ⊢
    exact hroot.of_memMut_disj hb hin hmut (show 0 + 2 ^ root ≤ cap by omega)
      (hdisj_sub 0 root (show 0 + 2 ^ root ≤ used by omega))
  refine ⟨tb, toff, rfl, hroot', fun r hr op bits val ho hbi hva h16 h64 hne hle => ?_⟩
  have hdisj_r := hdisj_sub 0 root (show 0 + 2 ^ root ≤ used by omega)
  have hor0 : (Int64.ofInt (toff.toInt + 4 * (r : Int))).toInt = toff.toInt + 4 * (r : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hor1 : (Int64.ofInt (toff.toInt + 4 * (r : Int) + 1)).toInt = toff.toInt + 4 * (r : Int) + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hor2 : (Int64.ofInt (toff.toInt + 4 * (r : Int) + 2)).toInt = toff.toInt + 4 * (r : Int) + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  have ho1 : Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * (r : Int))) (.int .u8) = some (.int .u8 op) := by
    rcases hdisj_r with hne_b | hhi | hlo
    · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb hne_b)] at ho
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor0]; omega)
          (by rw [hor0]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor0]; simp only [IntKind.bytes, IntKind.bits]; omega)] at ho
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at ho
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor0]; omega)
          (by rw [hor0]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor0]; simp only [IntKind.bytes, IntKind.bits]; omega)] at ho
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at ho
  have hbi1 : Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * (r : Int) + 1)) (.int .u8) = some (.int .u8 bits) := by
    rcases hdisj_r with hne_b | hhi | hlo
    · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb hne_b)] at hbi
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor1]; omega)
          (by rw [hor1]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor1]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hbi
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at hbi
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor1]; omega)
          (by rw [hor1]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor1]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hbi
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at hbi
  have hva1 : Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * (r : Int) + 2)) (.int .u16) = some (.int .u16 val) := by
    rcases hdisj_r with hne_b | hhi | hlo
    · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb hne_b)] at hva
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor2]; omega)
          (by rw [hor2]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor2]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hva
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at hva
    · by_cases hb_eq : b2 = tb
      · subst hb_eq
        rwa [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hor2]; omega)
          (by rw [hor2]; simp only [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hor2]; simp only [IntKind.bytes, IntKind.bits]; omega)] at hva
      · rwa [readVal_eq_of_blocks_eq tags (hmut.2.1 tb (Ne.symm hb_eq))] at hva
  have hs1 := hsubs r hr op bits val ho1 hbi1 hva1 h16 h64 hne hle
  exact hs1.of_memMut_disj hb hin hmut (by omega) (hdisj_sub val.toNat op.toNat hle)

/-- Any 2-entry `root = 1` valid Huffman table (`max == 0` or incomplete single-code)
automatically satisfies `TableBitsPrefix`. -/
theorem tableBitsPrefix_of_root_one_used_two {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {isDist : Bool}
    (hctv : CodeTableValid tags m (.ptr tb toff) 1 2 isDist) :
    TableBitsPrefix tags m (.ptr tb toff) 1 2 := by
  refine ⟨tb, toff, rfl, ?_, ?_⟩
  · intro i hi j hj bi bj hri hrj _
    obtain ⟨_, _, _, bi', _, hptr_i, _, hbi', _, _, hbi_lt, _, hsv_i⟩ := hctv.readSlot (show i < 2 by omega)
    injection hptr_i with h1 h2; subst h1 h2
    obtain ⟨_, _, _, bj', _, hptr_j, _, hbj', _, _, hbj_lt, _, hsv_j⟩ := hctv.readSlot (show j < 2 by omega)
    injection hptr_j with h1 h2; subst h1 h2
    rw [hbi'] at hri; injection hri with hv_i; injection hv_i with _ hbv_i
    rw [hbj'] at hrj; injection hrj with hv_j; injection hv_j with _ hbv_j
    have hbi_eq : bi.toNat = bi' := by
      rw [← hbv_i, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbi_lt]
    have hbj_eq : bj.toNat = bj' := by
      rw [← hbv_j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbj_lt]
    have hdec_i : decide (i < 2 ^ 1) = true := decide_eq_true hi
    have hdec_j : decide (j < 2 ^ 1) = true := decide_eq_true hj
    rcases hsv_i with ⟨h1_i, _, hle_i, _⟩
    rcases hsv_j with ⟨h1_j, _, hle_j, _⟩
    simp only [hdec_i, ↓reduceIte] at hle_i
    simp only [hdec_j, ↓reduceIte] at hle_j
    omega
  · intro r hr op bits val ho hbi hva h16 h64 hne hle
    obtain ⟨_, _, op', bits', val', hptr_r, ho', _, hva', hop_lt, _, hval_lt, hsv_r⟩ := hctv.readSlot (show r < 2 by omega)
    injection hptr_r with h1 h2; subst h1 h2
    rw [ho'] at ho; injection ho with hv_o; injection hv_o with _ hbv_o
    rw [hva'] at hva; injection hva with hv_v; injection hv_v with _ hbv_v
    have hop_eq : op.toNat = op' := by rw [← hbv_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop_lt]
    have hval_eq : val.toNat = val' := by rw [← hbv_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt]
    rw [hop_eq] at h16 h64 hne hle
    rw [hval_eq] at hle
    rcases hsv_r with ⟨_, _, _, hbody⟩
    simp only [h16, ne_eq, not_true_eq_false, ↓reduceIte, h64, hne, not_false_eq_true, and_self] at hbody
    rcases hbody with ⟨_, hop1, _, _, hval2, _⟩
    have hpow2 : 2 ≤ 2 ^ op' := by
      have : 2 ^ 1 ≤ 2 ^ op' := Nat.pow_le_pow_right (by omega) hop1
      simpa using this
    omega

set_option maxRecDepth 4096 in
private theorem lenfix_stride7_check :
    ∀ r : Fin 128, ∀ q : Fin 4,
      ((lenfixVals[r.val + 128 * q.val]!).2.1 == 7) = ((lenfixVals[r.val]!).2.1 == 7) := by
  decide

set_option maxRecDepth 4096 in
private theorem lenfix_stride8_check :
    ∀ r : Fin 256,
      decide ((lenfixVals[r.val]!).2.1 ≤ 8) = decide ((lenfixVals[r.val + 256]!).2.1 ≤ 8) := by
  decide

theorem prefixCodeTable_of_lenfix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hall : InitLibzAllProps prog gEnv m0 os0) (hb : BaseInv m0 os0 v owned m os)
    {b_lf : BlockId}
    (hlu : gEnv.lookup "lenfix" = some (b_lf, codeConstTy.array (some 512))) :
    PrefixCodeTable prog.tags m (.ptr b_lf 0) 9 512 false := by
  have hctv := codeTableValid_of_lenfix hall hb hlu
  refine ⟨hctv, b_lf, 0, rfl, ?_, ?_⟩
  · rcases hall.lenfix_prop with ⟨b', blk, hlu', hm0b, _, _, hsz, _, _, hslots⟩
    rw [hlu] at hlu'; cases hlu'
    have hmb : m.blocks b_lf = some blk :=
      BaseInv.global_block_eq_of_m0_size_ne hall.base hb hm0b (by omega)
    intro i hi j hj bi bj hri hrj hmod
    have hi512 : i < 512 := by simpa using hi
    have hj512 : j < 512 := by simpa using hj
    obtain ⟨opi, bitsi, vali, _, hbi_eq, _, _, hrbi0, _, hb7i, hb9i, _⟩ := hslots i hi512
    obtain ⟨opj, bitsj, valj, _, hbj_eq, _, _, hrbj0, _, hb7j, hb9j, _⟩ := hslots j hj512
    have hcast_i : Int64.ofInt ((0 : Int64).toInt + 4 * (i : Int) + 1) = Int64.ofNat (4 * i + 1) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    have hcast_j : Int64.ofInt ((0 : Int64).toInt + 4 * (j : Int) + 1) = Int64.ofNat (4 * j + 1) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    rw [hcast_i, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hrbi0] at hri
    rw [hcast_j, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hrbj0] at hrj
    injection hri with hvi; injection hvi with _ hbvi
    injection hrj with hvj; injection hvj with _ hbvj
    have hbi_nat : bi.toNat = (lenfixVals[i]!).2.1 := by
      rw [← hbvi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbi_eq]
    have hbj_nat : bj.toNat = (lenfixVals[j]!).2.1 := by
      rw [← hbvj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbj_eq]
    rw [hbi_nat] at hmod ⊢
    rw [hbj_nat]
    rw [hbi_eq] at hb7i hb9i
    rw [hbj_eq] at hb7j hb9j
    rcases (by omega : (lenfixVals[i]!).2.1 = 7 ∨ (lenfixVals[i]!).2.1 = 8 ∨ (lenfixVals[i]!).2.1 = 9) with
      h7 | h8 | h9
    · rw [h7] at hmod ⊢
      have h128 : 2 ^ 7 = 128 := by decide
      rw [h128] at hmod
      let r := i % 128
      have hr_lt : r < 128 := Nat.mod_lt i (by omega)
      have hqi_lt : i / 128 < 4 := by omega
      have hqj_lt : j / 128 < 4 := by omega
      have hi_decomp : r + 128 * (i / 128) = i := Nat.mod_add_div i 128
      have hj_decomp : r + 128 * (j / 128) = j := by
        dsimp only [r]; rw [← hmod]; exact Nat.mod_add_div j 128
      have hci := lenfix_stride7_check ⟨r, hr_lt⟩ ⟨i / 128, hqi_lt⟩
      have hcj := lenfix_stride7_check ⟨r, hr_lt⟩ ⟨j / 128, hqj_lt⟩
      dsimp only at hci hcj
      rw [hi_decomp, h7] at hci
      rw [hj_decomp, ← hci] at hcj
      have hj7 : (lenfixVals[j]!).2.1 = 7 := eq_of_beq (by simpa using hcj)
      omega
    · rw [h8] at hmod ⊢
      have h256 : 2 ^ 8 = 256 := by decide
      rw [h256] at hmod
      let r := i % 256
      have hr_lt : r < 256 := Nat.mod_lt i (by omega)
      have hchk := lenfix_stride8_check ⟨r, hr_lt⟩
      dsimp only at hchk
      have hi_cases : i = r ∨ i = r + 256 := by
        have := Nat.mod_add_div i 256; dsimp only [r]; omega
      have hj_cases : j = r ∨ j = r + 256 := by
        have := Nat.mod_add_div j 256; rw [hmod] at this; dsimp only [r]; omega
      have hr_le8 : decide ((lenfixVals[r]!).2.1 ≤ 8) = true := by
        rcases hi_cases with h_eq | h_eq
        · rw [← h_eq, h8]; decide
        · rw [hchk, ← h_eq, h8]; decide
      rcases hj_cases with h_eq | h_eq
      · rw [h_eq]; exact of_decide_eq_true hr_le8
      · rw [h_eq]; exact of_decide_eq_true (hchk ▸ hr_le8)
    · omega
  · rcases hall.lenfix_prop with ⟨b', blk, hlu', hm0b, _, _, _, _, _, hslots⟩
    rw [hlu] at hlu'; cases hlu'
    have hmb : m.blocks b_lf = some blk :=
      BaseInv.global_block_eq_of_m0_size_ne hall.base hb hm0b (by omega)
    intro r hr op bits val ho _ _ h16 h64 hne _
    have hr512 : r < 512 := by simpa using hr
    obtain ⟨opr, _, _, _, _, _, hro0, _, _, _, _, hkind⟩ := hslots r hr512
    have hcast_r : Int64.ofInt ((0 : Int64).toInt + 4 * (r : Int)) = Int64.ofNat (4 * r) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    rw [hcast_r, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hro0] at ho
    injection ho with hvo; injection hvo with _ hbvo
    have hop_lt : opr < 256 := by
      rcases hkind with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h21, _⟩ <;> omega
    have hop_nat : op.toNat = opr := by
      rw [← hbvo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop_lt]
    rw [hop_nat] at h16 h64 hne
    rcases hkind with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hge16, hle21, _⟩
    · exact False.elim (hne rfl)
    · simp at h64
    · simp at h64
    · have hchk16 : ∀ x : Fin 32, 16 ≤ x.val → x.val ≤ 21 → x.val &&& 16 ≠ 0 := by decide
      exact False.elim (hchk16 ⟨opr, by omega⟩ hge16 hle21 h16)

theorem prefixCodeTable_of_distfix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hall : InitLibzAllProps prog gEnv m0 os0) (hb : BaseInv m0 os0 v owned m os)
    {b_df : BlockId}
    (hlu : gEnv.lookup "distfix" = some (b_df, codeConstTy.array (some 32))) :
    PrefixCodeTable prog.tags m (.ptr b_df 0) 5 32 true := by
  have hctv := codeTableValid_of_distfix hall hb hlu
  rcases hall.distfix_prop with ⟨b', blk, hlu', hm0b, _, _, _, _, _, hslots⟩
  rw [hlu] at hlu'; cases hlu'
  have hmb : m.blocks b_df = some blk :=
    BaseInv.global_block_eq_of_m0_size_ne hall.base hb hm0b (by omega)
  refine ⟨hctv, b_df, 0, rfl, ?_, ?_⟩
  · intro i hi j hj bi bj hri hrj _
    have hi32 : i < 32 := by simpa using hi
    have hj32 : j < 32 := by simpa using hj
    obtain ⟨_, bitsi, _, _, _, _, _, hrbi0, _, hb5i, _⟩ := hslots i hi32
    obtain ⟨_, bitsj, _, _, _, _, _, hrbj0, _, hb5j, _⟩ := hslots j hj32
    have hcast_i : Int64.ofInt ((0 : Int64).toInt + 4 * (i : Int) + 1) = Int64.ofNat (4 * i + 1) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    have hcast_j : Int64.ofInt ((0 : Int64).toInt + 4 * (j : Int) + 1) = Int64.ofNat (4 * j + 1) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    rw [hcast_i, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hrbi0, hb5i] at hri
    rw [hcast_j, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hrbj0, hb5j] at hrj
    injection hri with hvi; injection hvi with _ hbvi
    injection hrj with hvj; injection hvj with _ hbvj
    rw [← hbvi, ← hbvj]; decide
  · intro r hr op _ _ ho _ _ h16 h64 _ _
    have hr32 : r < 32 := by simpa using hr
    obtain ⟨opr, _, _, _, _, _, hro0, _, _, _, hkind⟩ := hslots r hr32
    have hcast_r : Int64.ofInt ((0 : Int64).toInt + 4 * (r : Int)) = Int64.ofNat (4 * r) := by
      have h0 : (0 : Int64).toInt = 0 := rfl; rw [h0, Int.zero_add]; rfl
    rw [hcast_r, readVal_eq_of_blocks_eq prog.tags (hmb.trans hm0b.symm), hro0] at ho
    injection ho with hvo; injection hvo with _ hbvo
    have hop_lt : opr < 256 := by rcases hkind with ⟨rfl, _⟩ | ⟨_, h29, _⟩ <;> omega
    have hop_nat : op.toNat = opr := by
      rw [← hbvo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop_lt]
    rw [hop_nat] at h16 h64
    rcases hkind with ⟨rfl, _⟩ | ⟨hge16, hle29, _⟩
    · simp at h64
    · have hchk16 : ∀ x : Fin 32, 16 ≤ x.val → x.val ≤ 29 → x.val &&& 16 ≠ 0 := by decide
      exact False.elim (hchk16 ⟨opr, by omega⟩ hge16 hle29 h16)

/-! ## 2. Canonical Huffman Slot Exactness & `TableBitsPrefix` Reduction -/

/-- Byte-level preservation of a single 4-byte `code` table entry at `idx`. -/
def SlotUnchanged (tags : TypeEnv) (m1 m2 : Mem) (tb : BlockId) (toff : Int64) (idx : Nat) : Prop :=
  Sem.readVal tags m2 tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
    Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) ∧
  Sem.readVal tags m2 tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
    Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) ∧
  Sem.readVal tags m2 tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
    Sem.readVal tags m1 tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16)

theorem SlotUnchanged.refl (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64) (idx : Nat) :
    SlotUnchanged tags m m tb toff idx := ⟨rfl, rfl, rfl⟩

theorem SlotUnchanged.trans {tags : TypeEnv} {m1 m2 m3 : Mem} {tb : BlockId} {toff : Int64} {idx : Nat}
    (h12 : SlotUnchanged tags m1 m2 tb toff idx) (h23 : SlotUnchanged tags m2 m3 tb toff idx) :
    SlotUnchanged tags m1 m3 tb toff idx :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

theorem SlotUnchanged.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {tb : BlockId} {toff : Int64} {idx : Nat}
    (heq : m2.blocks tb = m1.blocks tb) :
    SlotUnchanged tags m1 m2 tb toff idx :=
  ⟨readVal_eq_of_blocks_eq tags heq _ _,
   readVal_eq_of_blocks_eq tags heq _ _,
   readVal_eq_of_blocks_eq tags heq _ _⟩

theorem SlotUnchanged.of_memMut_slot_ne {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {cap wIdx idx : Nat}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 tb (toff.toInt.toNat + 4 * wIdx) (toff.toInt.toNat + 4 * (wIdx + 1)))
    (hidx : idx < cap) (hne : idx ≠ wIdx) :
    SlotUnchanged tags m1 m2 tb toff idx := by
  have hbin := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have h0 : (Int64.ofInt (toff.toInt + 4 * idx)).toInt = toff.toInt + 4 * idx :=
    int64_ofInt_toInt (by omega) (by omega)
  have h1 : (Int64.ofInt (toff.toInt + 4 * idx + 1)).toInt = toff.toInt + 4 * idx + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h2 : (Int64.ofInt (toff.toInt + 4 * idx + 2)).toInt = toff.toInt + 4 * idx + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h0]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega),
    readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h1]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega),
    readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h2]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)⟩

theorem SlotValid.of_slotUnchanged {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {root used : Nat} {isDist : Bool} {idx : Nat}
    (hu : SlotUnchanged tags m1 m2 tb toff idx)
    (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  rcases h with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
  exact ⟨op, bits, val, hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2, b0, b1, b2, hv⟩

theorem PrefixCodeTable.of_slotUnchanged {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk2 : Block} {root count : Nat} {isDist : Bool}
    (hb2 : m2.blocks tb = some blk2)
    (hin2 : Mem.inBounds blk2 toff (4 * count) = true)
    (hal2 : Mem.isAligned blk2 toff 2 = true)
    (hslots : ∀ idx < count, SlotUnchanged tags m1 m2 tb toff idx)
    (h : PrefixCodeTable tags m1 (.ptr tb toff) root count isDist) :
    PrefixCodeTable tags m2 (.ptr tb toff) root count isDist := by
  rcases h with ⟨⟨h1, h2, h3, h4, tb', toff', _blk1, hptr, _hb1, _hin1, _hal1, hctv⟩,
    tb'', toff'', hptr2, hroot, hsubs⟩
  injection hptr with e1 e2; subst e1 e2
  injection hptr2 with e1 e2; subst e1 e2
  have hbin2 := inBounds_iff.mp hin2
  have hszlt2 := blk2.sizeLt; rw [ptrDiffLimit_val] at hszlt2
  refine ⟨⟨h1, h2, h3, h4, tb, toff, blk2, rfl, hb2, hin2, hal2, fun i hi => ?_⟩,
    tb, toff, rfl, ?_, ?_⟩
  · obtain ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hsv⟩ := hctv i hi
    have hu := hslots i hi
    exact ⟨op, bits, val, hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2, b0, b1, b2, hsv⟩
  · intro i hi j hj bi bj hri hrj hmod
    have hui := hslots i (Nat.lt_of_lt_of_le hi h3)
    have huj := hslots j (Nat.lt_of_lt_of_le hj h3)
    exact hroot i hi j hj bi bj (hui.2.1.symm.trans hri) (huj.2.1.symm.trans hrj) hmod
  · intro r hr op bits val ho hbi hva h16 h64 hne hle i hi j hj bi bj hri hrj hmod
    have hur := hslots r (Nat.lt_of_lt_of_le hr h3)
    have hsub := hsubs r hr op bits val (hur.1.symm.trans ho) (hur.2.1.symm.trans hbi)
      (hur.2.2.symm.trans hva) h16 h64 hne hle
    have hpow_o := Nat.two_pow_pos op.toNat
    have hbase : (Int64.ofInt (toff.toInt + 4 * (val.toNat : Int))).toInt =
        toff.toInt + 4 * (val.toNat : Int) := int64_ofInt_toInt (by omega) (by omega)
    have hoi : Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (val.toNat : Int))).toInt + 4 * (i : Int) + 1) =
        Int64.ofInt (toff.toInt + 4 * ((val.toNat + i : Nat) : Int) + 1) := by
      rw [hbase]; congr 1; omega
    have hoj : Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (val.toNat : Int))).toInt + 4 * (j : Int) + 1) =
        Int64.ofInt (toff.toInt + 4 * ((val.toNat + j : Nat) : Int) + 1) := by
      rw [hbase]; congr 1; omega
    have hui := hslots (val.toNat + i) (by omega)
    have huj := hslots (val.toNat + j) (by omega)
    have hri1 : Sem.readVal tags m1 tb
        (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (val.toNat : Int))).toInt + 4 * (i : Int) + 1)) (.int .u8) =
        some (.int .u8 bi) := by rw [hoi] at hri ⊢; exact hui.2.1.symm.trans hri
    have hrj1 : Sem.readVal tags m1 tb
        (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (val.toNat : Int))).toInt + 4 * (j : Int) + 1)) (.int .u8) =
        some (.int .u8 bj) := by rw [hoj] at hrj ⊢; exact huj.2.1.symm.trans hrj
    exact hsub i hi j hj bi bj hri1 hrj1 hmod

/-- Canonical exactness for a written subtable slot `nextOff + offset`. -/
def SubSlotExact (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64)
    (f : Nat → Nat) (codes root used nextOff curr grpP : Nat) (isDist : Bool) (offset : Nat) : Prop :=
  SlotValid tags m tb toff root used isDist (nextOff + offset) ∧
  ∃ sym < Tc f codes 15,
    root < lenAt f codes sym ∧
    lenAt f codes sym ≤ root + curr ∧
    pre f codes root sym = grpP ∧
    rev curr offset / 2 ^ (curr - (lenAt f codes sym - root)) =
      Math.Inftrees.val f codes sym % 2 ^ (lenAt f codes sym - root) ∧
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * (nextOff + offset) + 1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 (lenAt f codes sym - root)))

theorem SubSlotExact.of_slotUnchanged {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat} {codes root used nextOff curr grpP : Nat}
    {isDist : Bool} {offset : Nat}
    (hu : SlotUnchanged tags m1 m2 tb toff (nextOff + offset))
    (h : SubSlotExact tags m1 tb toff f codes root used nextOff curr grpP isDist offset) :
    SubSlotExact tags m2 tb toff f codes root used nextOff curr grpP isDist offset := by
  rcases h with ⟨hsv, sym, hsym, hgt, hle, hpre, hrev, hrd⟩
  exact ⟨SlotValid.of_slotUnchanged hu hsv, sym, hsym, hgt, hle, hpre, hrev, hu.2.1.trans hrd⟩

/-- Canonical exactness for a root slot `idx < 2 ^ root` during Loop 7. -/
def RootSlotExact (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64)
    (f : Nat → Nat) (codes root used nextOff drop low curr : Nat) (isDist : Bool) (idx : Nat) : Prop :=
  SlotValid tags m tb toff root used isDist idx ∧
  ((∃ op val sym,
      sym < Tc f codes 15 ∧
      lenAt f codes sym ≤ root ∧
      (op = 0 ∨ op &&& 16 ≠ 0 ∨ op &&& 64 ≠ 0) ∧
      rev root idx / 2 ^ (root - lenAt f codes sym) = Math.Inftrees.val f codes sym ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 op)) ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (lenAt f codes sym))) ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 val))) ∨
   (∃ subCurr subOff grpSym,
      1 ≤ subCurr ∧ subCurr + root ≤ 15 ∧ 2 ^ root ≤ subOff ∧
      grpSym < Tc f codes 15 ∧ root < lenAt f codes grpSym ∧
      Math.Inftrees.val f codes grpSym % 2 ^ (lenAt f codes grpSym - root) = 0 ∧
      idx = rev root (pre f codes root grpSym) ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 subCurr)) ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 root)) ∧
      Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 subOff)) ∧
      ((drop = root ∧ idx = low ∧ subCurr = curr ∧ subOff = nextOff) ∨
       (subOff + 2 ^ subCurr ≤ nextOff ∧
        SubtableBitsPrefix tags m tb (Int64.ofInt (toff.toInt + 4 * subOff)) subCurr))))

theorem RootSlotExact.mono_nextOff {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat}
    {codes root used nextOff1 nextOff2 drop low curr : Nat} {isDist : Bool} {idx : Nat}
    (hle : nextOff1 ≤ nextOff2) (hd0 : drop = 0) (hr1 : 1 ≤ root)
    (h : RootSlotExact tags m tb toff f codes root used nextOff1 drop low curr isDist idx) :
    RootSlotExact tags m tb toff f codes root used nextOff2 drop low curr isDist idx := by
  rcases h with ⟨hsv, hor⟩
  refine ⟨hsv, ?_⟩
  rcases hor with hleaf | ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hact⟩
  · exact Or.inl hleaf
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
    rcases hact with ⟨hdr, _⟩ | ⟨hfit, hsubP⟩
    · omega
    · exact Or.inr ⟨Nat.le_trans hfit hle, hsubP⟩

theorem RootSlotExact.of_memMut_slot_outside {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {f : Nat → Nat}
    {codes root used nextOff drop low curr cap wIdx : Nat} {isDist : Bool} {idx : Nat}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 tb (toff.toInt.toNat + 4 * wIdx) (toff.toInt.toNat + 4 * (wIdx + 1)))
    (hidx_cap : idx < cap) (hnext_cap : nextOff ≤ cap) (hne : idx ≠ wIdx)
    (hout : wIdx < 2 ^ root ∨ nextOff ≤ wIdx)
    (h : RootSlotExact tags m1 tb toff f codes root used nextOff drop low curr isDist idx) :
    RootSlotExact tags m2 tb toff f codes root used nextOff drop low curr isDist idx := by
  have hu := SlotUnchanged.of_memMut_slot_ne (tags := tags) hb hin hmut hidx_cap hne
  rcases h with ⟨hsv, hor⟩
  refine ⟨SlotValid.of_slotUnchanged hu hsv, ?_⟩
  rcases hor with ⟨op, val, sym, hs, hle, hlf, hdiv, hr0, hr1, hr2⟩ |
      ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, hr0, hr1, hr2, hact⟩
  · exact Or.inl ⟨op, val, sym, hs, hle, hlf, hdiv,
      hu.1.trans hr0, hu.2.1.trans hr1, hu.2.2.trans hr2⟩
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7,
      hu.1.trans hr0, hu.2.1.trans hr1, hu.2.2.trans hr2, ?_⟩
    rcases hact with hcur | ⟨hfit, hsubP⟩
    · exact Or.inl hcur
    · refine Or.inr ⟨hfit, hsubP.of_memMut_disj hb hin hmut (Nat.le_trans hfit hnext_cap) ?_⟩
      rcases hout with hlt_r | hge_n
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

theorem rev_div_eq_of_mod_eq {W d i j : Nat}
    (hd : d ≤ W) (hi : i < 2 ^ W) (hj : j < 2 ^ W)
    (hmod : j % 2 ^ d = i % 2 ^ d) :
    rev W j / 2 ^ (W - d) = rev W i / 2 ^ (W - d) := by
  have hrm_j := rev_mod_pow (W - d) d (rev W j)
  have hrm_i := rev_mod_pow (W - d) d (rev W i)
  rw [show d + (W - d) = W by omega, rev_rev W j, Nat.mod_eq_of_lt hj] at hrm_j
  rw [show d + (W - d) = W by omega, rev_rev W i, Nat.mod_eq_of_lt hi] at hrm_i
  have hpow : 2 ^ W = 2 ^ d * 2 ^ (W - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hlt_j : rev W j / 2 ^ (W - d) < 2 ^ d :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpow ▸ rev_lt W j)
  have hlt_i : rev W i / 2 ^ (W - d) < 2 ^ d :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpow ▸ rev_lt W i)
  exact rev_inj_lt hlt_j hlt_i (by rw [← hrm_j, ← hrm_i, hmod])

theorem canK_mono {f : Nat → Nat} {n i j : Nat}
    (hcomp : Complete f n) (hij : i ≤ j) (hj : j ≤ Tc f n 15) :
    canK f n i ≤ canK f n j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hlt : i + k < Tc f n MAXBITS := by unfold MAXBITS; omega
    have hstep := canK_succ hcomp hlt
    have hprev := ih (by omega)
    have hpos := Nat.two_pow_pos (MAXBITS - lenAt f n (i + k))
    rw [show i + (k + 1) = i + k + 1 by omega]
    omega

theorem canK_interval_unique {f : Nat → Nat} {n x sym1 sym2 : Nat}
    (hcomp : Complete f n) (hs1 : sym1 < Tc f n 15) (hs2 : sym2 < Tc f n 15)
    (hlo1 : canK f n sym1 ≤ x) (hhi1 : x < canK f n (sym1 + 1))
    (hlo2 : canK f n sym2 ≤ x) (hhi2 : x < canK f n (sym2 + 1)) :
    sym1 = sym2 := by
  rcases Nat.lt_trichotomy sym1 sym2 with hlt | heq | hgt
  · have hm := canK_mono hcomp (show sym1 + 1 ≤ sym2 by omega) (by omega)
    omega
  · exact heq
  · have hm := canK_mono hcomp (show sym2 + 1 ≤ sym1 by omega) (by omega)
    omega

private theorem subSlot_in_canK {f : Nat → Nat} {codes root curr grpP offset sym : Nat}
    (hcomp : Complete f codes) (hsym : sym < Tc f codes 15)
    (hgt : root < lenAt f codes sym) (hle : lenAt f codes sym ≤ root + curr)
    (hrc15 : root + curr ≤ 15)
    (hpre : pre f codes root sym = grpP)
    (hdiv : rev curr offset / 2 ^ (curr - (lenAt f codes sym - root)) =
      Math.Inftrees.val f codes sym % 2 ^ (lenAt f codes sym - root)) :
    let kVal := (grpP * 2 ^ curr + rev curr offset) * 2 ^ (15 - (root + curr))
    canK f codes sym ≤ kVal ∧ kVal < canK f codes (sym + 1) := by
  let l := lenAt f codes sym
  let d := l - root
  have hval_decomp : grpP * 2 ^ d + Math.Inftrees.val f codes sym % 2 ^ d =
      Math.Inftrees.val f codes sym := by
    rw [← hpre]; unfold pre
    have hdm := Nat.div_add_mod (Math.Inftrees.val f codes sym) (2 ^ d)
    rw [Nat.mul_comm] at hdm; exact hdm
  have hpow_c : 2 ^ curr = 2 ^ d * 2 ^ (curr - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hrev_dm : 2 ^ (curr - d) * (Math.Inftrees.val f codes sym % 2 ^ d) + rev curr offset % 2 ^ (curr - d) =
      rev curr offset := by
    have hdm0 := Nat.div_add_mod (rev curr offset) (2 ^ (curr - d))
    rwa [hdiv] at hdm0
  have hrem_lt := Nat.mod_lt (rev curr offset) (Nat.two_pow_pos (curr - d))
  have hsum_eq : grpP * 2 ^ curr + rev curr offset =
      Math.Inftrees.val f codes sym * 2 ^ (curr - d) + rev curr offset % 2 ^ (curr - d) := by
    calc grpP * 2 ^ curr + rev curr offset
        = grpP * (2 ^ d * 2 ^ (curr - d)) + rev curr offset := by rw [hpow_c]
      _ = grpP * (2 ^ d * 2 ^ (curr - d)) +
            (2 ^ (curr - d) * (Math.Inftrees.val f codes sym % 2 ^ d) + rev curr offset % 2 ^ (curr - d)) := by
          conv => lhs; rhs; rw [← hrev_dm]
      _ = (grpP * 2 ^ d + Math.Inftrees.val f codes sym % 2 ^ d) * 2 ^ (curr - d) +
            rev curr offset % 2 ^ (curr - d) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (curr - d)) (Math.Inftrees.val f codes sym % 2 ^ d)]
          omega
      _ = Math.Inftrees.val f codes sym * 2 ^ (curr - d) + rev curr offset % 2 ^ (curr - d) := by
          rw [hval_decomp]
  have hpow_15 : 2 ^ (curr - d) * 2 ^ (15 - (root + curr)) = 2 ^ (15 - l) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hk_lo : canK f codes sym = Math.Inftrees.val f codes sym * 2 ^ (15 - l) :=
    canK_lt_eq (by unfold MAXBITS; exact hsym)
  have hk_hi : canK f codes (sym + 1) = canK f codes sym + 2 ^ (15 - l) :=
    canK_succ hcomp (by unfold MAXBITS; exact hsym)
  dsimp only
  rw [hsum_eq, Nat.add_mul, Nat.mul_assoc, hpow_15, ← hk_lo, hk_hi]
  have hlt_prod : rev curr offset % 2 ^ (curr - d) * 2 ^ (15 - (root + curr)) < 2 ^ (15 - l) := by
    rw [← hpow_15]
    exact Nat.mul_lt_mul_of_pos_right hrem_lt (Nat.two_pow_pos _)
  omega

/-- Once every `offset < 2 ^ curr` in a subtable satisfies `SubSlotExact`, the entire subtable
satisfies `SubtableBitsPrefix`. -/
theorem subtableBitsPrefix_of_subSlots {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block}
    {f : Nat → Nat} {codes root used nextOff curr grpP cap : Nat} {isDist : Bool}
    (hcomp : Complete f codes)
    (_hb : m.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hfit : nextOff + 2 ^ curr ≤ cap) (hrc15 : root + curr ≤ 15)
    (hslots : ∀ offset < 2 ^ curr,
      SubSlotExact tags m tb toff f codes root used nextOff curr grpP isDist offset) :
    SubtableBitsPrefix tags m tb (Int64.ofInt (toff.toInt + 4 * nextOff)) curr := by
  have hbin := inBounds_iff.mp hin
  have htn : (toff.toInt.toNat : Int) = toff.toInt := Int.toNat_of_nonneg hbin.1
  have hpowC := Nat.two_pow_pos curr
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hbase_int : (Int64.ofInt (toff.toInt + 4 * (nextOff : Int))).toInt =
      toff.toInt + 4 * (nextOff : Int) := int64_ofInt_toInt (by omega) (by omega)
  intro i hi j hj bi bj hri hrj hmod
  obtain ⟨_, sym_i, hsi, hgti, hlei, hprei, hdivi, hrdi⟩ := hslots i hi
  obtain ⟨_, sym_j, hsj, hgtj, hlej, hprej, hdivj, hrdj⟩ := hslots j hj
  have ho_i : Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (nextOff : Int))).toInt + 4 * (i : Int) + 1) =
      Int64.ofInt (toff.toInt + 4 * ((nextOff : Int) + (i : Int)) + 1) := by
    rw [hbase_int]; congr 1; omega
  have ho_j : Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (nextOff : Int))).toInt + 4 * (j : Int) + 1) =
      Int64.ofInt (toff.toInt + 4 * ((nextOff : Int) + (j : Int)) + 1) := by
    rw [hbase_int]; congr 1; omega
  have hri' : Sem.readVal tags m tb (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (nextOff : Int))).toInt + 4 * (i : Int) + 1)) (.int .u8) =
      some (.int .u8 bi) := hri
  have hrj' : Sem.readVal tags m tb (Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (nextOff : Int))).toInt + 4 * (j : Int) + 1)) (.int .u8) =
      some (.int .u8 bj) := hrj
  rw [ho_i, hrdi] at hri'
  rw [ho_j, hrdj] at hrj'
  injection hri' with hvi; injection hvi with _ hbvi
  injection hrj' with hvj; injection hvj with _ hbvj
  have hbi_eq : bi.toNat = lenAt f codes sym_i - root := by
    rw [← hbvi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbj_eq : bj.toNat = lenAt f codes sym_j - root := by
    rw [← hbvj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbi_eq] at hmod
  have hrev_eq := rev_div_eq_of_mod_eq (W := curr) (d := lenAt f codes sym_i - root)
    (by omega) hi hj hmod
  have hj_in_i := subSlot_in_canK hcomp hsi hgti hlei hrc15 hprei (hrev_eq.trans hdivi)
  have hj_in_j := subSlot_in_canK hcomp hsj hgtj hlej hrc15 hprej hdivj
  have hsym_eq := canK_interval_unique hcomp hsi hsj hj_in_i.1 hj_in_i.2 hj_in_j.1 hj_in_j.2
  rw [hbi_eq, hbj_eq, hsym_eq]
  exact Nat.le_refl _

private theorem rootLeaf_in_canK {f : Nat → Nat} {codes root idx sym : Nat}
    (hcomp : Complete f codes) (hsym : sym < Tc f codes 15)
    (hle : lenAt f codes sym ≤ root) (hr15 : root ≤ 15)
    (hdiv : rev root idx / 2 ^ (root - lenAt f codes sym) = Math.Inftrees.val f codes sym) :
    let kVal := rev root idx * 2 ^ (15 - root)
    canK f codes sym ≤ kVal ∧ kVal < canK f codes (sym + 1) := by
  let l := lenAt f codes sym
  have hdm := Nat.div_add_mod (rev root idx) (2 ^ (root - l))
  have hrem_lt := Nat.mod_lt (rev root idx) (Nat.two_pow_pos (root - l))
  rw [hdiv, Nat.mul_comm] at hdm
  have hpow : 2 ^ (root - l) * 2 ^ (15 - root) = 2 ^ (15 - l) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hk_lo : canK f codes sym = Math.Inftrees.val f codes sym * 2 ^ (15 - l) :=
    canK_lt_eq (by unfold MAXBITS; exact hsym)
  have hk_hi : canK f codes (sym + 1) = canK f codes sym + 2 ^ (15 - l) :=
    canK_succ hcomp (by unfold MAXBITS; exact hsym)
  dsimp only
  rw [← hdm, Nat.add_mul, Nat.mul_assoc, hpow, ← hk_lo, hk_hi]
  have hlt_prod : rev root idx % 2 ^ (root - l) * 2 ^ (15 - root) < 2 ^ (15 - l) := by
    rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hrem_lt (Nat.two_pow_pos _)
  omega

/-- Once every root slot `< 2 ^ root` satisfies `RootSlotExact` with no remaining active subtable
(`nextOff = used` and `drop = 0`), `TableBitsPrefix` holds. -/
theorem tableBitsPrefix_of_rootSlots {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat} {codes root used : Nat} {isDist : Bool}
    (hcomp : Complete f codes) (hfits : Fits f codes)
    (h1r : 1 ≤ root) (hr15 : root ≤ 15) (hused16 : used < 65536)
    (hroots : ∀ idx < 2 ^ root,
      RootSlotExact tags m tb toff f codes root used used 0 0 0 isDist idx) :
    TableBitsPrefix tags m (.ptr tb toff) root used := by
  refine ⟨tb, toff, rfl, ?_, ?_⟩
  · intro i hi j hj bi bj hri hrj hmod
    obtain ⟨_, hor_i⟩ := hroots i hi
    obtain ⟨_, hor_j⟩ := hroots j hj
    rcases hor_i with ⟨opi, vali, sym_i, hsi, hlei, _, hdivi, _, hrbi, _⟩ |
        ⟨subCi, subOi, grpSi, _, _, _, _, _, _, _, _, hrbi, _, _⟩
    · rw [hrbi] at hri; injection hri with hvi; injection hvi with _ hbvi
      have hb_si := lenAt_bounds (f := f) (n := codes) (by unfold MAXBITS; exact hsi)
      have hbi_eq : bi.toNat = lenAt f codes sym_i := by
        rw [← hbvi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MAXBITS at hb_si; omega)]
      rw [hbi_eq] at hmod
      have hrev_eq := rev_div_eq_of_mod_eq hlei hi hj hmod
      have hj_in_i := rootLeaf_in_canK hcomp hsi hlei hr15 (hrev_eq.trans hdivi)
      rcases hor_j with ⟨opj, valj, sym_j, hsj, hlej, _, hdivj, _, hrbj, _⟩ |
          ⟨subCj, subOj, grpSj, _, _, _, hgsj, hgt_gj, hal_gj, hj_rev, _, _, _, _⟩
      · rw [hrbj] at hrj; injection hrj with hvj; injection hvj with _ hbvj
        have hb_sj := lenAt_bounds (f := f) (n := codes) (by unfold MAXBITS; exact hsj)
        have hbj_eq : bj.toNat = lenAt f codes sym_j := by
          rw [← hbvj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MAXBITS at hb_sj; omega)]
        have hj_in_j := rootLeaf_in_canK hcomp hsj hlej hr15 hdivj
        have hsym_eq := canK_interval_unique hcomp hsi hsj hj_in_i.1 hj_in_i.2 hj_in_j.1 hj_in_j.2
        rw [hbi_eq, hbj_eq, hsym_eq]
        exact Nat.le_refl _
      · exfalso
        have hpre_lt : pre f codes root grpSj < 2 ^ root :=
          pre_lt hfits (by unfold MAXBITS; exact hgsj) (by omega)
        have hrev_j : rev root j = pre f codes root grpSj := by
          rw [hj_rev, rev_rev, Nat.mod_eq_of_lt hpre_lt]
        have hdm := Nat.div_add_mod (Math.Inftrees.val f codes grpSj) (2 ^ (lenAt f codes grpSj - root))
        rw [hal_gj, Nat.add_zero] at hdm
        have hb_gj := lenAt_bounds (f := f) (n := codes) (by unfold MAXBITS; exact hgsj)
        have hk_gj : canK f codes grpSj = pre f codes root grpSj * 2 ^ (15 - root) := by
          rw [canK_lt_eq (by unfold MAXBITS; exact hgsj), ← hdm]
          unfold pre
          rw [Nat.mul_comm (2 ^ (lenAt f codes grpSj - root)) _, Nat.mul_assoc, ← Nat.pow_add,
            show lenAt f codes grpSj - root + (MAXBITS - lenAt f codes grpSj) = 15 - root by
              unfold MAXBITS at *; omega]
        have hsym_lt_gj : sym_i < grpSj := by
          by_cases hle_sg : grpSj ≤ sym_i
          · have hm := lenAt_mono hle_sg (by unfold MAXBITS; exact hsi)
            omega
          · omega
        have hm := canK_mono hcomp (show sym_i + 1 ≤ grpSj by omega) (by omega)
        have hkVal_eq : rev root j * 2 ^ (15 - root) = canK f codes grpSj := by
          rw [hrev_j, hk_gj]
        dsimp only at hj_in_i
        omega
    · have hri0 := hri
      rw [hrbi] at hri; injection hri with hvi; injection hvi with _ hbvi
      have hbi_eq : bi.toNat = root := by
        rw [← hbvi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hbi_eq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hmod
      subst hmod
      rw [hri0] at hrj; injection hrj with hvj; injection hvj with _ hbvj
      rw [hbvj]
      exact Nat.le_refl _
  · intro r hr op _ val ho _ hva h16 h64 hne _
    obtain ⟨_, hor_r⟩ := hroots r hr
    rcases hor_r with ⟨opr, valr, sym_r, _, _, hleaf, _, hro, _, _⟩ |
        ⟨subC, subO, grpS, hsc1, hscr15, _, _, _, _, _, hro, _, hrva, hdone⟩
    · rw [hro] at ho; injection ho with hvo; injection hvo with _ hbvo
      exfalso
      have hop_eq : op.toNat = opr % 256 := by rw [← hbvo, BitVec.toNat_ofNat]
      have hmod16 : (opr % 256) &&& 16 = opr &&& 16 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [show (256 : Nat) = 2 ^ 8 by rfl]
        simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
        have : (16 : Nat) = 2 ^ 4 := rfl
        rw [this, Nat.testBit_two_pow]
        by_cases hk : 4 = k
        · subst hk; simp
        · simp [hk]
      have hmod64 : (opr % 256) &&& 64 = opr &&& 64 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [show (256 : Nat) = 2 ^ 8 by rfl]
        simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
        have : (64 : Nat) = 2 ^ 6 := rfl
        rw [this, Nat.testBit_two_pow]
        by_cases hk : 6 = k
        · subst hk; simp
        · simp [hk]
      rw [hop_eq, hmod16] at h16
      rw [hop_eq, hmod64] at h64
      rcases hleaf with rfl | h16' | h64'
      · simp [hop_eq] at hne
      · exact h16' h16
      · exact h64' h64
    · rw [hro] at ho; injection ho with hvo; injection hvo with _ hbvo
      rw [hrva] at hva; injection hva with hvv; injection hvv with _ hbvv
      rcases hdone with ⟨hd0, _⟩ | ⟨hle_u, hsubP⟩
      · omega
      · have hop_eq : op.toNat = subC := by
          rw [← hbvo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hpow_pos := Nat.two_pow_pos subC
        have hval_eq : val.toNat = subO := by
          rw [← hbvv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hval_eq, hop_eq]
        exact hsubP

/-! ## 3. Bit-Buffer Arithmetic & Quantifier-Free Huffman Decode Loop Lemmas -/

theorem pullbyte_hold_lt {hold bits byte : Nat}
    (hh : hold < 2 ^ bits) (hb : byte < 256) :
    hold + byte * 2 ^ bits < 2 ^ (bits + 8) := by
  have hpow : 2 ^ (bits + 8) = 256 * 2 ^ bits := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  have hle : byte * 2 ^ bits + 2 ^ bits ≤ 256 * 2 ^ bits := by
    have : (byte + 1) * 2 ^ bits ≤ 256 * 2 ^ bits :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  omega

theorem bv64_pullbyte_toNat {hold bits : Nat} (b : BitVec 8)
    (hh : hold < 2 ^ bits) (hbits : bits ≤ 56) :
    (BitVec.ofNat 64 hold + (BitVec.ofNat 64 b.toNat <<< bits)).toNat =
      hold + b.toNat * 2 ^ bits := by
  have hb_lt := b.isLt
  have hsum_lt : hold + b.toNat * 2 ^ bits < 2 ^ 64 := by
    have h1 := pullbyte_hold_lt hh hb_lt
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hh64 : hold < 2 ^ 64 := by omega
  have hsh_lt : b.toNat * 2 ^ bits < 2 ^ 64 := by omega
  have hb64 : b.toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hsum_lt]

theorem bv64_dropbits_toNat {hold bits n : Nat}
    (hh : hold < 2 ^ bits) (hbits : bits < 64) (hn : n ≤ bits) :
    (BitVec.ofNat 64 hold >>> n).toNat = hold / 2 ^ n ∧
    hold / 2 ^ n < 2 ^ (bits - n) := by
  have hh64 : hold < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hh64, Nat.shiftRight_eq_div_pow]
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add,
      show bits - n + n = bits by omega]
    exact hh

theorem bv32_bits_mask_toNat (hold n : Nat) (hn : n < 32) :
    ((BitVec.ofNat 32 hold) &&& ((1#32 <<< n) - 1#32)).toNat =
      hold % 2 ^ n := by
  have hpow32 : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hn
  have h1_lt : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have hsh_toNat : (1#32 <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft]
    change 1 <<< n % 2 ^ 32 = 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow32]
  have hmask : ((1#32 <<< n) - 1#32).toNat = 2 ^ n - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · rw [hsh_toNat]; rfl
    · rw [BitVec.le_def, hsh_toNat]; exact h1_lt
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 2 ^ n ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd hold hdvd

private theorem mod_add_mul_pow_eq {hold bits byte d : Nat} (hd : d ≤ bits) :
    (hold + byte * 2 ^ bits) % 2 ^ d = hold % 2 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.pow_add, show byte * (2 ^ d * 2 ^ k) = byte * 2 ^ k * 2 ^ d by ac_rfl,
    Nat.add_mul_mod_self_right]

private theorem mod_pow_mod_pow_eq {x a b : Nat} (hab : a ≤ b) :
    (x % 2 ^ b) % 2 ^ a = x % 2 ^ a :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hab)

private theorem div_pow_mod_pow_eq {x r d : Nat} :
    (x / 2 ^ r) % 2 ^ d = (x % 2 ^ (r + d)) / 2 ^ r := by
  have hP := Nat.two_pow_pos r
  have hdm := Nat.div_add_mod x (2 ^ (r + d))
  have hrem_lt := Nat.mod_lt x (Nat.two_pow_pos (r + d))
  have hpow : 2 ^ (r + d) = 2 ^ r * 2 ^ d := Nat.pow_add 2 r d
  have hdiv_lt : (x % 2 ^ (r + d)) / 2 ^ r < 2 ^ d :=
    (Nat.div_lt_iff_lt_mul hP).mpr (by rw [Nat.mul_comm, ← hpow]; exact hrem_lt)
  have hx_div : x / 2 ^ r = 2 ^ d * (x / 2 ^ (r + d)) + (x % 2 ^ (r + d)) / 2 ^ r := by
    conv => lhs; rw [← hdm, hpow,
      show 2 ^ r * 2 ^ d * (x / (2 ^ r * 2 ^ d)) = 2 ^ r * (2 ^ d * (x / (2 ^ r * 2 ^ d))) by ac_rfl]
    rw [Nat.mul_add_div hP, ← hpow]
  rw [hx_div, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv_lt]

/-- Quantifier-free loop invariant on `(hold, bits)` for a root Huffman `for (;;)` decode loop. -/
def RootDecodeInv (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64)
    (root hold bits : Nat) : Prop :=
  bits ≤ 22 ∧ hold < 2 ^ bits ∧
  (bits < 8 ∨
   ∀ bi : BitVec 8,
     Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * (hold % 2 ^ root) + 1)) (.int .u8) =
       some (.int .u8 bi) →
     bits - bi.toNat < 8)

theorem RootDecodeInv.init {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {root hold bits : Nat} (hlt8 : bits < 8) (hh : hold < 2 ^ bits) :
    RootDecodeInv tags m tb toff root hold bits :=
  ⟨by omega, hh, Or.inl hlt8⟩

theorem RootDecodeInv.break_lt8 {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {root hold bits : Nat} {bi : BitVec 8}
    (hinv : RootDecodeInv tags m tb toff root hold bits)
    (hrd : Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * (hold % 2 ^ root) + 1)) (.int .u8) =
      some (.int .u8 bi)) :
    bits - bi.toNat < 8 := by
  rcases hinv.2.2 with hlt8 | hfn
  · omega
  · exact hfn bi hrd

theorem RootDecodeInv.pull_step {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {root hold bits byte : Nat} {bi : BitVec 8}
    (hpref : SubtableBitsPrefix tags m tb toff root)
    (hr15 : root ≤ 15)
    (hinv : RootDecodeInv tags m tb toff root hold bits)
    (hrd : Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * (hold % 2 ^ root) + 1)) (.int .u8) =
      some (.int .u8 bi))
    (hbi_root : bi.toNat ≤ root)
    (hnot_le : ¬ bi.toNat ≤ bits)
    (hbyte : byte < 256) :
    bits ≤ 14 ∧
    22 - (bits + 8) < 22 - bits ∧
    RootDecodeInv tags m tb toff root (hold + byte * 2 ^ bits) (bits + 8) := by
  have hbits14 : bits ≤ 14 := by omega
  refine ⟨hbits14, by omega, by omega, pullbyte_hold_lt hinv.2.1 hbyte, Or.inr ?_⟩
  intro bj hrd_j
  by_cases hle_j : bj.toNat ≤ bits
  · exfalso
    have hbj_root : bj.toNat ≤ root := by omega
    let idx := hold % 2 ^ root
    let idx' := (hold + byte * 2 ^ bits) % 2 ^ root
    have hidx_lt : idx < 2 ^ root := Nat.mod_lt _ (Nat.two_pow_pos root)
    have hidx'_lt : idx' < 2 ^ root := Nat.mod_lt _ (Nat.two_pow_pos root)
    have hmod : idx % 2 ^ bj.toNat = idx' % 2 ^ bj.toNat := by
      dsimp only [idx, idx']
      rw [mod_pow_mod_pow_eq hbj_root, mod_pow_mod_pow_eq hbj_root,
        mod_add_mul_pow_eq hle_j]
    have hbi_le_bj := hpref idx' hidx'_lt idx hidx_lt bj bi hrd_j hrd hmod
    omega
  · omega

/-- Quantifier-free loop invariant on `(hold, bits)` for a 2nd-level subtable `for (;;)` decode loop. -/
def SubDecodeInv (tags : TypeEnv) (m : Mem) (tb : BlockId) (baseOff : Int64)
    (root subOp hold bits : Nat) : Prop :=
  root ≤ bits ∧ bits ≤ 22 ∧ hold < 2 ^ bits ∧
  (bits - root < 8 ∨
   ∀ bi : BitVec 8,
     Sem.readVal tags m tb
         (Int64.ofInt (baseOff.toInt + 4 * ((hold % 2 ^ (root + subOp)) / 2 ^ root) + 1))
         (.int .u8) = some (.int .u8 bi) →
     bits - (root + bi.toNat) < 8)

theorem SubDecodeInv.init {tags : TypeEnv} {m : Mem} {tb : BlockId} {baseOff : Int64}
    {root subOp hold bits : Nat}
    (hr_le : root ≤ bits) (hr15 : root ≤ 15) (hlt8 : bits - root < 8) (hh : hold < 2 ^ bits) :
    SubDecodeInv tags m tb baseOff root subOp hold bits :=
  ⟨hr_le, by omega, hh, Or.inl hlt8⟩

theorem SubDecodeInv.break_lt8 {tags : TypeEnv} {m : Mem} {tb : BlockId} {baseOff : Int64}
    {root subOp hold bits : Nat} {bi : BitVec 8}
    (hinv : SubDecodeInv tags m tb baseOff root subOp hold bits)
    (hrd : Sem.readVal tags m tb
        (Int64.ofInt (baseOff.toInt + 4 * ((hold % 2 ^ (root + subOp)) / 2 ^ root) + 1))
        (.int .u8) = some (.int .u8 bi)) :
    bits - (root + bi.toNat) < 8 := by
  rcases hinv.2.2.2 with hlt8 | hfn
  · omega
  · exact hfn bi hrd

theorem SubDecodeInv.pull_step {tags : TypeEnv} {m : Mem} {tb : BlockId} {baseOff : Int64}
    {root subOp hold bits byte : Nat} {bi : BitVec 8}
    (hpref : SubtableBitsPrefix tags m tb baseOff subOp)
    (hr_bi15 : root + bi.toNat ≤ 15)
    (hinv : SubDecodeInv tags m tb baseOff root subOp hold bits)
    (hrd : Sem.readVal tags m tb
        (Int64.ofInt (baseOff.toInt + 4 * ((hold % 2 ^ (root + subOp)) / 2 ^ root) + 1))
        (.int .u8) = some (.int .u8 bi))
    (hnot_le : ¬ root + bi.toNat ≤ bits)
    (hbyte : byte < 256) :
    bits ≤ 14 ∧
    22 - (bits + 8) < 22 - bits ∧
    SubDecodeInv tags m tb baseOff root subOp (hold + byte * 2 ^ bits) (bits + 8) := by
  have hbits14 : bits ≤ 14 := by omega
  have hr_le : root ≤ bits := hinv.1
  refine ⟨hbits14, by omega, by omega, by omega, pullbyte_hold_lt hinv.2.2.1 hbyte, Or.inr ?_⟩
  intro bj hrd_j
  by_cases hle_j : root + bj.toNat ≤ bits
  · exfalso
    let hold' := hold + byte * 2 ^ bits
    let k := (hold % 2 ^ (root + subOp)) / 2 ^ root
    let k' := (hold' % 2 ^ (root + subOp)) / 2 ^ root
    by_cases hfull : root + subOp ≤ bits
    · have heq_mod : hold' % 2 ^ (root + subOp) = hold % 2 ^ (root + subOp) :=
        mod_add_mul_pow_eq hfull
      have hk_eq : k' = k := by dsimp only [k, k']; rw [heq_mod]
      have hrd' : Sem.readVal tags m tb (Int64.ofInt (baseOff.toInt + 4 * (k : Int) + 1)) (.int .u8) =
          some (.int .u8 bi) := hrd
      have hrd_j' : Sem.readVal tags m tb (Int64.ofInt (baseOff.toInt + 4 * (k' : Int) + 1)) (.int .u8) =
          some (.int .u8 bj) := hrd_j
      rw [hk_eq, hrd'] at hrd_j'
      injection hrd_j' with hv; injection hv with _ hbv
      rw [hbv] at hnot_le
      exact hnot_le hle_j
    · have hbj_sub : bj.toNat < subOp := by omega
      have hpow_rs : 2 ^ (root + subOp) = 2 ^ root * 2 ^ subOp := Nat.pow_add 2 root subOp
      have hk_lt : k < 2 ^ subOp :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos root)).mpr
          (by rw [Nat.mul_comm, ← hpow_rs]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      have hk'_lt : k' < 2 ^ subOp :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos root)).mpr
          (by rw [Nat.mul_comm, ← hpow_rs]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      have hmod : k % 2 ^ bj.toNat = k' % 2 ^ bj.toNat := by
        dsimp only [k, k', hold']
        rw [div_pow_mod_pow_eq, div_pow_mod_pow_eq,
          mod_pow_mod_pow_eq (show root + bj.toNat ≤ root + subOp by omega),
          mod_pow_mod_pow_eq (show root + bj.toNat ≤ root + subOp by omega),
          mod_add_mul_pow_eq hle_j]
      have hbi_le_bj := hpref k' hk'_lt k hk_lt bj bi hrd_j hrd hmod
      omega
  · omega

/-! ## 4. Nonzero-Return `ContPost` Lifting (`vcStmtListGen_mono_nonzero_ret`) -/

def isNonzeroInt32RetExpr : CExpr → Bool
  | .lit 1 .i32 _ _ _ => true
  | .unary .neg (.lit 1 .i32 _ _ _) => true
  | _ => false

mutual
def onlyNonzeroRet : AnnStmt → Bool
  | .nop | .expr _ | .breakStmt | .continueStmt => true
  | .block ss => onlyNonzeroRetList ss
  | .ifStmt _ t f? =>
    onlyNonzeroRet t && match f? with | none => true | some f => onlyNonzeroRet f
  | .whileLoop _ body _ _ | .doWhileLoop body _ _ _ | .forLoop _ _ _ body _ _ =>
    onlyNonzeroRet body
  | .switchStmt _ body | .caseStmt _ body | .defaultStmt body =>
    onlyNonzeroRet body
  | .returnStmt (some e) => isNonzeroInt32RetExpr e
  | _ => false

def onlyNonzeroRetList : List AnnStmt → Bool
  | [] => true
  | hd :: tl => onlyNonzeroRet hd && onlyNonzeroRetList tl
end

private theorem noLabel_of_onlyNonzeroRet :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => onlyNonzeroRet s = true → ∀ lbl, AnnStmt.annHasLabel lbl s = false
      | .inr ss => onlyNonzeroRetList ss = true → ∀ lbl, AnnStmt.annHasLabelList lbl ss = false
  | .inl s => by
    intro h lbl
    cases s with
    | nop | expr _ | breakStmt | continueStmt | returnStmt _ => rfl
    | block ss =>
      simp only [onlyNonzeroRet] at h
      exact noLabel_of_onlyNonzeroRet (.inr ss) h lbl
    | ifStmt c t f? =>
      cases f? with
      | none =>
        simp only [onlyNonzeroRet, Bool.and_true] at h
        simp [AnnStmt.annHasLabel, noLabel_of_onlyNonzeroRet (.inl t) h lbl]
      | some f =>
        simp only [onlyNonzeroRet, Bool.and_eq_true] at h
        simp [AnnStmt.annHasLabel, noLabel_of_onlyNonzeroRet (.inl t) h.1 lbl,
          noLabel_of_onlyNonzeroRet (.inl f) h.2 lbl]
    | whileLoop _ body _ _ | doWhileLoop body _ _ _ | forLoop _ _ _ body _ _
    | switchStmt _ body | caseStmt _ body | defaultStmt body =>
      simp only [onlyNonzeroRet] at h
      exact noLabel_of_onlyNonzeroRet (.inl body) h lbl
    | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | ifJoin _ _ _ _ | doWhileGotos _ _ _ _ _ | labelStmt _ _ | gotoStmt _
    | fallthrough | asmStmt _ =>
      simp [onlyNonzeroRet] at h
  | .inr ss => by
    intro h lbl
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [onlyNonzeroRetList, Bool.and_eq_true] at h
      simp [AnnStmt.annHasLabelList, noLabel_of_onlyNonzeroRet (.inl hd) h.1 lbl,
        noLabel_of_onlyNonzeroRet (.inr tl) h.2 lbl]
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

private theorem findGotoAnn_none_of_onlyNonzeroRet (lbl : String) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => onlyNonzeroRet s = true → AnnStmt.findGotoAnn lbl s = none
      | .inr ss => onlyNonzeroRetList ss = true → AnnStmt.findGotoAnnList lbl ss = none
  | .inl s => by
    intro h
    cases s with
    | nop | expr _ | breakStmt | continueStmt | returnStmt _
    | whileLoop _ _ _ _ | doWhileLoop _ _ _ _ | forLoop _ _ _ _ _ _ => rfl
    | block ss =>
      simp only [onlyNonzeroRet] at h
      rw [findGotoAnn_block_mk, findGotoAnn_none_of_onlyNonzeroRet lbl (.inr ss) h]; rfl
    | ifStmt c t f? =>
      cases f? with
      | none =>
        simp only [onlyNonzeroRet, Bool.and_true] at h
        rw [findGotoAnn_ifStmt_none_mk, findGotoAnn_none_of_onlyNonzeroRet lbl (.inl t) h,
          noLabel_of_onlyNonzeroRet (.inl t) h lbl]; rfl
      | some f =>
        simp only [onlyNonzeroRet, Bool.and_eq_true] at h
        rw [findGotoAnn_ifStmt_some_mk, findGotoAnn_none_of_onlyNonzeroRet lbl (.inl t) h.1,
          noLabel_of_onlyNonzeroRet (.inl t) h.1 lbl]
        exact findGotoAnn_none_of_onlyNonzeroRet lbl (.inl f) h.2
    | switchStmt scrut body =>
      simp only [onlyNonzeroRet] at h
      rw [findGotoAnn_switchStmt_mk, findGotoAnn_none_of_onlyNonzeroRet lbl (.inl body) h]; rfl
    | caseStmt _ body | defaultStmt body =>
      simp only [onlyNonzeroRet] at h
      exact findGotoAnn_none_of_onlyNonzeroRet lbl (.inl body) h
    | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | ifJoin _ _ _ _ | doWhileGotos _ _ _ _ _ | labelStmt _ _ | gotoStmt _
    | fallthrough | asmStmt _ =>
      simp [onlyNonzeroRet] at h
  | .inr ss => by
    intro h
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [onlyNonzeroRetList, Bool.and_eq_true] at h
      rw [findGotoAnnList_cons_mk, findGotoAnn_none_of_onlyNonzeroRet lbl (.inl hd) h.1,
        noLabel_of_onlyNonzeroRet (.inl hd) h.1 lbl]
      exact findGotoAnn_none_of_onlyNonzeroRet lbl (.inr tl) h.2
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

private theorem findSwitchAnn_ifStmt_eq (scrut : Int) (wantDef : Bool) (c : CExpr)
    (t : AnnStmt) (f? : Option AnnStmt) :
    AnnStmt.findSwitchAnn scrut wantDef (.ifStmt c t f?) =
      match AnnStmt.findSwitchAnn scrut wantDef t with
      | some s => some s
      | none => match f? with | some f => AnnStmt.findSwitchAnn scrut wantDef f | none => none := by
  cases f? <;> · delta AnnStmt.findSwitchAnn; dsimp only [AnnStmt.brecOn, AnnStmt.brecOn.go]; rfl

private theorem onlyNonzeroRet_findSwitchAnn (scrut : Int) (wantDef : Bool) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => onlyNonzeroRet s = true →
          ∀ tgt, AnnStmt.findSwitchAnn scrut wantDef s = some tgt → onlyNonzeroRet tgt = true
      | .inr ss => onlyNonzeroRetList ss = true →
          ∀ res, AnnStmt.findSwitchAnnList scrut wantDef ss = some res → onlyNonzeroRetList res = true
  | .inl s => by
    intro h tgt hf
    cases s with
    | caseStmt v body =>
      simp only [onlyNonzeroRet] at h
      change (if !wantDef && v == scrut then some body else AnnStmt.findSwitchAnn scrut wantDef body) = some tgt at hf
      by_cases hc : (!wantDef && v == scrut) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact h
      · have hcf : (!wantDef && v == scrut) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hf
        exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inl body) h tgt hf
    | defaultStmt body =>
      simp only [onlyNonzeroRet] at h
      change (if wantDef then some body else AnnStmt.findSwitchAnn scrut wantDef body) = some tgt at hf
      cases wantDef
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf
        exact onlyNonzeroRet_findSwitchAnn scrut false (.inl body) h tgt hf
      · simp only [↓reduceIte, Option.some.injEq] at hf; subst hf; exact h
    | block ss =>
      simp only [onlyNonzeroRet] at h
      change (AnnStmt.findSwitchAnnList scrut wantDef ss).map .block = some tgt at hf
      cases hfl : AnnStmt.findSwitchAnnList scrut wantDef ss with
      | none => simp [hfl] at hf
      | some res =>
        simp only [hfl, Option.map_some, Option.some.injEq] at hf
        subst hf
        exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inr ss) h res hfl
    | ifStmt c t f? =>
      rw [findSwitchAnn_ifStmt_eq] at hf
      cases f? with
      | none =>
        simp only [onlyNonzeroRet, Bool.and_true] at h
        cases ht : AnnStmt.findSwitchAnn scrut wantDef t with
        | none => simp [ht] at hf
        | some s =>
          simp only [ht, Option.some.injEq] at hf; subst hf
          exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inl t) h _ ht
      | some f =>
        simp only [onlyNonzeroRet, Bool.and_eq_true] at h
        cases ht : AnnStmt.findSwitchAnn scrut wantDef t with
        | some s =>
          simp only [ht, Option.some.injEq] at hf; subst hf
          exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inl t) h.1 _ ht
        | none =>
          simp only [ht] at hf
          exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inl f) h.2 _ hf
    | labelStmt _ _ | ifJoin _ _ _ _ => simp [onlyNonzeroRet] at h
    | nop | expr _ | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | whileLoop _ _ _ _ | doWhileLoop _ _ _ _ | doWhileGotos _ _ _ _ _
    | forLoop _ _ _ _ _ _ | switchStmt _ _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _
    | fallthrough | asmStmt _ =>
      change none = some tgt at hf; cases hf
  | .inr ss => by
    intro h res hf
    cases ss with
    | nil => change none = some res at hf; cases hf
    | cons hd tl =>
      simp only [onlyNonzeroRetList, Bool.and_eq_true] at h
      change (match AnnStmt.findSwitchAnn scrut wantDef hd with
          | some found => some (found :: tl)
          | none => AnnStmt.findSwitchAnnList scrut wantDef tl) = some res at hf
      cases hhd : AnnStmt.findSwitchAnn scrut wantDef hd with
      | some found =>
        simp only [hhd, Option.some.injEq] at hf; subst hf
        simp [onlyNonzeroRetList, onlyNonzeroRet_findSwitchAnn scrut wantDef (.inl hd) h.1 found hhd, h.2]
      | none =>
        simp only [hhd] at hf
        exact onlyNonzeroRet_findSwitchAnn scrut wantDef (.inr tl) h.2 res hf
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

private theorem onlyNonzeroRet_findSwitchAnnTarget {scrut : Int} {body tgt : AnnStmt}
    (h : onlyNonzeroRet body = true)
    (htgt : AnnStmt.findSwitchAnnTarget scrut body = some tgt) :
    onlyNonzeroRet tgt = true := by
  unfold AnnStmt.findSwitchAnnTarget at htgt
  cases hf : AnnStmt.findSwitchAnn scrut false body with
  | some s =>
    simp only [hf, Option.orElse_some, Option.some.injEq] at htgt; subst htgt
    exact onlyNonzeroRet_findSwitchAnn scrut false (.inl body) h _ hf
  | none =>
    simp only [hf, Option.orElse_none] at htgt
    exact onlyNonzeroRet_findSwitchAnn scrut true (.inl body) h _ htgt

private theorem isNonzeroInt32RetExpr_cases {e : CExpr} (h : isNonzeroInt32RetExpr e = true) :
    (∃ a b c, e = .lit 1 .i32 a b c) ∨ (∃ a b c, e = .unary .neg (.lit 1 .i32 a b c)) := by
  unfold isNonzeroInt32RetExpr at h
  split at h
  · exact Or.inl ⟨_, _, _, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩
  · cases h

/-- Continuation implication where `onReturn` is only constrained on nonzero `.i32` returns. -/
def ContPostLeNonzeroRet (k1 k2 : ContPost) : Prop :=
  (∀ s', k1.normal s' → k2.normal s') ∧
  (∀ s', k1.onBreak s' → k2.onBreak s') ∧
  (∀ s', k1.onContinue s' → k2.onContinue s') ∧
  (∀ rv m' os', rv ≠ .int .i32 0 → k1.onReturn rv m' os' → k2.onReturn rv m' os') ∧
  (∀ lbl s', k1.onGoto lbl s' → k2.onGoto lbl s')

private theorem vcStmt_mono_nonzero_aux (strict : Bool) (prog : Prog) (cfg : PointerConfig)
    (contracts : ContractEnv) (baseEnv : Env) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl stmt => onlyNonzeroRet stmt = true → ∀ (k1 k2 : ContPost) (s : SymState),
          ContPostLeNonzeroRet k1 k2 →
          vcStmtGen strict prog cfg contracts baseEnv (.int .i32) k1 s stmt →
          vcStmtGen strict prog cfg contracts baseEnv (.int .i32) k2 s stmt
      | .inr ss => onlyNonzeroRetList ss = true → ∀ (k1 k2 : ContPost) (s : SymState),
          ContPostLeNonzeroRet k1 k2 →
          vcStmtListGen strict prog cfg contracts baseEnv (.int .i32) k1 s ss →
          vcStmtListGen strict prog cfg contracts baseEnv (.int .i32) k2 s ss
  | .inl stmt => by
    intro hok k1 k2 s hle hvc
    cases stmt with
    | nop => rw [vcStmtGen_nop_mk] at hvc ⊢; exact hle.1 s hvc
    | expr e =>
      rw [vcStmtGen_expr_mk] at hvc ⊢
      exact vcExprDiscard_mono (fun s1 _ _ => hle.1 s1) hvc
    | breakStmt => rw [vcStmtGen_breakStmt_mk] at hvc ⊢; exact hle.2.1 s hvc
    | continueStmt => rw [vcStmtGen_continueStmt_mk] at hvc ⊢; exact hle.2.2.1 s hvc
    | block ss =>
      simp only [onlyNonzeroRet] at hok
      cases ss with
      | nil => rw [vcStmtGen_block_nil_mk] at hvc ⊢; exact hle.1 s hvc
      | cons hd tl =>
        rw [vcStmtGen_block_cons_mk] at hvc ⊢
        refine vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inr (hd :: tl)) hok _ _ s ?_ hvc
        exact ⟨fun s' => hle.1 _, fun s' => hle.2.1 _, fun s' => hle.2.2.1 _,
          hle.2.2.2.1, fun lbl s' => hle.2.2.2.2 lbl _⟩
    | ifStmt c t f? =>
      cases f? with
      | none =>
        simp only [onlyNonzeroRet, Bool.and_true] at hok
        rw [vcStmtGen_ifStmt_none_mk] at hvc ⊢
        refine vcExprR_mono (fun vc _ s1 _ _ hbr => ?_) hvc
        unfold vcBranch at hbr ⊢
        cases hvt : vcTruthy vc with
        | none => simp [hvt] at hbr
        | some P =>
          simp only [hvt] at hbr ⊢
          exact ⟨fun hp => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl t) hok
            k1 k2 s1 hle (hbr.1 hp), fun hnp => hle.1 s1 (hbr.2 hnp)⟩
      | some f =>
        simp only [onlyNonzeroRet, Bool.and_eq_true] at hok
        rw [vcStmtGen_ifStmt_some_mk] at hvc ⊢
        refine vcExprR_mono (fun vc _ s1 _ _ hbr => ?_) hvc
        unfold vcBranch at hbr ⊢
        cases hvt : vcTruthy vc with
        | none => simp [hvt] at hbr
        | some P =>
          simp only [hvt] at hbr ⊢
          exact ⟨fun hp => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl t) hok.1
            k1 k2 s1 hle (hbr.1 hp),
            fun hnp => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl f) hok.2
            k1 k2 s1 hle (hbr.2 hnp)⟩
    | whileLoop c body Inv meas =>
      simp only [onlyNonzeroRet] at hok
      cases s
      rw [vcStmtGen_whileLoop_mk] at hvc ⊢
      refine ⟨hvc.1, fun n s1 hinv => vcExprR_mono (fun vc _ s2 _ _ hbr => ?_) (hvc.2 n s1 hinv)⟩
      unfold vcBranch at hbr ⊢
      cases hvt : vcTruthy vc with
      | none => simp [hvt] at hbr
      | some P =>
        simp only [hvt] at hbr ⊢
        refine ⟨fun hp => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok
          _ _ s2 ?_ (hbr.1 hp), fun hnp => hle.1 s2 (hbr.2 hnp)⟩
        exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
          fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
    | doWhileLoop body c Inv meas =>
      simp only [onlyNonzeroRet] at hok
      cases s with | mk regs stack mem os =>
      let s0 : SymState := ⟨regs, stack, mem, os⟩
      rw [vcStmtGen_doWhileLoop_mk] at hvc ⊢
      refine ⟨hvc.1, fun n s1 hinv => ?_⟩
      have ha : ∀ s2, (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
          vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k1.normal s3)) →
          (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
          vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k2.normal s3)) := by
        intro s2
        refine vcExprR_mono fun vc _ s3 _ _ hbr => ?_
        unfold vcBranch at hbr ⊢
        cases hvt : vcTruthy vc with
        | none => simp [hvt] at hbr
        | some P => simp only [hvt] at hbr ⊢; exact ⟨hbr.1, fun hnp => hle.1 s3 (hbr.2 hnp)⟩
      refine vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok _ _ s1 ?_ (hvc.2 n s1 hinv)
      exact ⟨ha, hle.1, ha, hle.2.2.2.1, fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
    | forLoop init? c? stp? body Inv meas =>
      simp only [onlyNonzeroRet] at hok
      cases s
      rw [vcStmtGen_forLoop_mk] at hvc ⊢
      refine ⟨hvc.1, fun n s1 hinv => ?_⟩
      have hstep := hvc.2 n s1 hinv
      cases c? with
      | some c =>
        dsimp only at hstep ⊢
        refine vcExprR_mono (fun vc _ s2 _ _ hbr => ?_) hstep
        unfold vcBranch at hbr ⊢
        cases hvt : vcTruthy vc with
        | none => simp [hvt] at hbr
        | some P =>
          simp only [hvt] at hbr ⊢
          refine ⟨fun hp => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok
            _ _ s2 ?_ (hbr.1 hp), fun hnp => hle.1 s2 (hbr.2 hnp)⟩
          exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
            fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
      | none =>
        dsimp only at hstep ⊢
        refine vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok _ _ s1 ?_ hstep
        exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
          fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
    | switchStmt scrut body =>
      simp only [onlyNonzeroRet] at hok
      rw [vcStmtGen_switchStmt_mk] at hvc ⊢
      refine vcExprR_mono (fun v _ s1 _ _ ⟨ki, iv, hvi, hsw⟩ => ⟨ki, iv, hvi, ?_⟩) hvc
      cases htgt : AnnStmt.findSwitchAnnTarget iv body with
      | none =>
        rw [htgt] at hsw
        dsimp only [vcSwitchCont] at hsw ⊢
        exact ⟨hsw.1, hle.1 s1 hsw.2⟩
      | some tgt =>
        rw [htgt] at hsw
        dsimp only [vcSwitchCont] at hsw ⊢
        have _hlt : sizeOf tgt < sizeOf body := AnnStmt.findSwitchAnnTarget_sizeOf_lt htgt
        have hok_tgt := onlyNonzeroRet_findSwitchAnnTarget hok htgt
        refine ⟨hsw.1, vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl tgt) hok_tgt
          _ _ s1 ?_ hsw.2⟩
        exact ⟨hle.1, hle.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2⟩
    | caseStmt _ body =>
      simp only [onlyNonzeroRet] at hok
      rw [vcStmtGen_caseStmt_mk] at hvc ⊢
      exact vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok k1 k2 s hle hvc
    | defaultStmt body =>
      simp only [onlyNonzeroRet] at hok
      rw [vcStmtGen_defaultStmt_mk] at hvc ⊢
      exact vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl body) hok k1 k2 s hle hvc
    | returnStmt val? =>
      cases s with | mk regs stack mem os =>
      cases val? with
      | none => simp [onlyNonzeroRet] at hok
      | some e =>
        change isNonzeroInt32RetExpr e = true at hok
        rcases isNonzeroInt32RetExpr_cases hok with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
        · rw [vcStmtGen_returnStmt_some_mk] at hvc ⊢
          simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32] at hvc ⊢
          exact hle.2.2.2.1 _ _ _ (by intro heq; injection heq with _ hbv; revert hbv; decide) hvc
        · let s0 : SymState := { regs := regs, stack := stack, mem := mem, os := os }
          let bv_neg1 : BitVec IntKind.i32.bits :=
            BitVec.ofInt IntKind.i32.bits
              (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits
                (-(valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1)))))
          rw [vcStmtGen_returnStmt_some_mk, vcExprR_unary_mk, vcExprR_lit_mk] at hvc ⊢
          change _ ∧ k1.onReturn (.int .i32 bv_neg1) s0.exitFn os at hvc
          change _ ∧ k2.onReturn (.int .i32 bv_neg1) s0.exitFn os
          exact ⟨hvc.1, hle.2.2.2.1 _ _ _
            (by intro heq; injection heq with _ hbv; revert hbv; decide) hvc.2⟩
    | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | ifJoin _ _ _ _ | doWhileGotos _ _ _ _ _ | labelStmt _ _ | gotoStmt _
    | fallthrough | asmStmt _ =>
      simp [onlyNonzeroRet] at hok
  | .inr ss => by
    intro hok k1 k2 s hle hvc
    cases ss with
    | nil => rw [vcStmtListGen_nil_mk] at hvc ⊢; exact hle.1 s hvc
    | cons hd tl =>
      simp only [onlyNonzeroRetList, Bool.and_eq_true] at hok
      cases tl with
      | nil =>
        rw [vcStmtListGen_singleton_mk] at hvc ⊢
        exact vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl hd) hok.1
          k1 k2 s hle hvc
      | cons t1 trest =>
        cases s
        have hno_tl := noLabel_of_onlyNonzeroRet (.inr (t1 :: trest)) hok.2
        rw [vcStmtListGen_cons_mk] at hvc ⊢
        refine vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inl hd) hok.1 _ _ _ ?_ hvc
        refine ⟨fun s1 => vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inr (t1 :: trest))
          hok.2 k1 k2 s1 hle,
          hle.2.1, hle.2.2.1, hle.2.2.2.1, fun lbl s1 => ?_⟩
        have hfn := findGotoAnn_none_of_onlyNonzeroRet lbl (.inr (t1 :: trest)) hok.2
        dsimp only
        split
        · next tgt fs hbad => rw [hfn] at hbad; cases hbad
        · exact fun hgt => ⟨hno_tl lbl, hle.2.2.2.2 lbl s1 hgt.2⟩
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

theorem vcStmtListGen_mono_nonzero_ret {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {k1 k2 : ContPost}
    {s : SymState} {ss : List AnnStmt}
    (hok : onlyNonzeroRetList ss = true)
    (hn : ∀ s', k1.normal s' → k2.normal s')
    (hb : ∀ s', k1.onBreak s' → k2.onBreak s')
    (hc : ∀ s', k1.onContinue s' → k2.onContinue s')
    (hr : ∀ rv m' os', rv ≠ .int .i32 0 → k1.onReturn rv m' os' → k2.onReturn rv m' os')
    (hg : ∀ lbl s', k1.onGoto lbl s' → k2.onGoto lbl s')
    (hvc : vcStmtListGen strict prog cfg contracts baseEnv (.int .i32) k1 s ss) :
    vcStmtListGen strict prog cfg contracts baseEnv (.int .i32) k2 s ss :=
  vcStmt_mono_nonzero_aux strict prog cfg contracts baseEnv (.inr ss) hok k1 k2 s
    ⟨hn, hb, hc, hr, hg⟩ hvc

end Zlib.Proof.Infback
