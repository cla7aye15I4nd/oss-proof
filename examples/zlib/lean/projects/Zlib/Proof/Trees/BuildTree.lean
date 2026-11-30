import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.BuildTreeSetup
import Zlib.Proof.Trees.BuildTreeLoops

/-!
# `build_tree` Entry, Loops 0–1, & `buildTreeSpec` (`Zlib.Proof.TreesBuildTree`)

Completes the modular verification of `build_tree` (`Zlib/Code/trees.c.lean:245–295`):
- `btLoop1_pure_step` & `buildTree_loop1_body_vc` & `buildTree_loop1_vc`: Loop 1 dummy-leaf insertion (`< 2` active leaves).
- `buildTree_loop0_body_vc` & `buildTree_vcFn`: entry declarations, Loop 0 scan, and connection to Loop 1–3.
- `buildTreeSpec : FrozenCallSpec`.

Every theorem is `≤ 250` LOC and the file is `≤ 2,000` LOC.
-/

namespace Zlib.Proof.TreesBuildTree

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesBuildTreeLoops

set_option maxRecDepth 4096

/-! ## 1. Loop 1 (`while (s->heap_len < 2)`) -/

private theorem btLoop1_pure_step {tk : TreeKind} {k : Nat} {mc : Int}
    {freq0 H1 : Nat → Nat} {D : Nat → Bool}
    (hk_lt : k < 2)
    (hmc_inv : (k = 0 ∧ mc = -1) ∨
      (1 ≤ k ∧ 0 ≤ mc ∧ mc < (tk.elems : Int) ∧ (2 ≤ k → 1 ≤ mc) ∧
       (∀ i, 1 ≤ i → i ≤ k → H1 i ≤ mc.toNat) ∧
       (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = mc.toNat)))
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ k → 1 ≤ i' → i' ≤ k → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = u) ↔ (freq0 u ≠ 0 ∨ D u = true))
    (hD_prop : ∀ u, D u = true → u < 3 ∧ freq0 u = 0) :
    let nd : Nat := if mc < 2 then (mc + 1).toNat else 0
    let mc' : Int := if mc < 2 then mc + 1 else mc
    let H1' : Nat → Nat := fun i => if i = k + 1 then nd else H1 i
    let D' : Nat → Bool := fun u => if u = nd then true else D u
    nd < 3 ∧ nd < tk.elems ∧ -1 ≤ mc ∧ mc < 286 ∧ 0 ≤ mc' ∧ mc' < (tk.elems : Int) ∧
    freq0 nd = 0 ∧ D nd = false ∧
    (1 ≤ k + 1 ∧ 0 ≤ mc' ∧ mc' < (tk.elems : Int) ∧ (2 ≤ k + 1 → 1 ≤ mc') ∧
     (∀ i, 1 ≤ i → i ≤ k + 1 → H1' i ≤ mc'.toNat) ∧
     (∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ H1' i = mc'.toNat)) ∧
    (∀ i i', 1 ≤ i → i ≤ k + 1 → 1 ≤ i' → i' ≤ k + 1 → H1' i = H1' i' → i = i') ∧
    (∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ H1' i = u) ↔ (freq0 u ≠ 0 ∨ D' u = true)) ∧
    (∀ u, D' u = true → u < 3 ∧ freq0 u = 0) := by
  have hel19 := TreeKind.elems_ge_19 tk
  have htk_b := tk.bounds
  intro nd mc' H1' D'
  rcases hmc_inv with ⟨rfl, rfl⟩ | ⟨hk1, hmc0, hmc_el, _, hH1_le, i_mc, hi_mc1, hi_mck, hi_mc_eq⟩
  · have hnd0 : nd = 0 := by decide
    have hmc0' : mc' = 0 := by decide
    have h0_zero : ∀ u < tk.elems, freq0 u = 0 ∧ D u = false := by
      intro u hu
      have hnot : ¬ (freq0 u ≠ 0 ∨ D u = true) := by
        rw [← hH1_iff u hu]; rintro ⟨i, hi1, hi0, _⟩; omega
      exact ⟨Classical.not_not.mp (fun hnz => hnot (Or.inl hnz)),
        Bool.eq_false_iff.mpr (fun hd => hnot (Or.inr hd))⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      (h0_zero 0 (by omega)).1, (h0_zero 0 (by omega)).2,
      ⟨by omega, by omega, by omega, fun h2 => by omega,
       fun i hi1 hi2 => by rw [show i = 1 by omega]; simp [H1', hnd0, hmc0'],
       1, Nat.le_refl _, Nat.le_refl _, by simp [H1', hnd0, hmc0']⟩,
      fun i i' hi1 hi2 hi1' hi2' _ => by omega,
      fun u hu => ?_, fun u hu => ?_⟩
    · simp only [(h0_zero u hu).1, ne_eq, not_true_eq_false, false_or, D', hnd0]
      constructor
      · rintro ⟨i, hi1, hi2, rfl⟩
        rw [show i = 1 by omega]; simp [H1', hnd0]
      · intro h
        by_cases hu0 : u = 0
        · subst hu0; exact ⟨1, Nat.le_refl _, Nat.le_refl _, by simp [H1', hnd0]⟩
        · simp only [hu0, ↓reduceIte] at h
          rw [(h0_zero u hu).2] at h; cases h
    · dsimp only [D'] at hu
      by_cases eu : u = nd
      · subst eu; exact ⟨by omega, (h0_zero nd (by omega)).1⟩
      · simp only [eu, ↓reduceIte] at hu; exact hD_prop u hu
  · have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    have hi_eq1 : i_mc = 1 := by omega
    subst hi_eq1
    have hnd_lt3 : nd < 3 := by dsimp only [nd]; split <;> omega
    have hnd_el : nd < tk.elems := by omega
    have hnot_nd : ¬ (freq0 nd ≠ 0 ∨ D nd = true) := by
      rw [← hH1_iff nd hnd_el]
      rintro ⟨i, hi1, hi2, hi_eq⟩
      have : i = 1 := by omega
      subst this; rw [hi_mc_eq] at hi_eq
      dsimp only [nd] at hi_eq; split at hi_eq <;> omega
    have hnd_f0 : freq0 nd = 0 := Classical.not_not.mp (fun hnz => hnot_nd (Or.inl hnz))
    have hnd_Df : D nd = false := Bool.eq_false_iff.mpr (fun hd => hnot_nd (Or.inr hd))
    have hne_1_nd : H1 1 ≠ nd := by rw [hi_mc_eq]; dsimp only [nd]; split <;> omega
    refine ⟨hnd_lt3, hnd_el, by omega, by omega,
      by dsimp only [mc']; split <;> omega,
      by dsimp only [mc']; split <;> omega,
      hnd_f0, hnd_Df,
      ⟨by omega, by dsimp only [mc']; split <;> omega, by dsimp only [mc']; split <;> omega,
       fun _ => by dsimp only [mc']; split <;> omega,
       fun i hi1 hi2 => by
         by_cases ei : i = 2
         · subst ei; dsimp only [H1', nd, mc']; simp only [↓reduceIte]; split <;> omega
         · have : i = 1 := by omega
           subst this; dsimp only [H1', mc']; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte, hi_mc_eq]; split <;> omega,
       if hlt2 : mc < 2 then ⟨2, by omega, Nat.le_refl _, by simp [H1', nd, mc', hlt2]⟩
       else ⟨1, Nat.le_refl _, by omega, by simp [H1', mc', hlt2, hi_mc_eq]⟩⟩,
      fun i i' hi1 hi2 hi1' hi2' heq => by
        by_cases e1 : i = 2 <;> by_cases e2 : i' = 2
        · omega
        · have : i' = 1 := by omega
          subst e1 this; simp only [H1', ↓reduceIte, show (1 : Nat) ≠ 2 by decide] at heq; exact absurd heq.symm hne_1_nd
        · have : i = 1 := by omega
          subst this e2; simp only [H1', ↓reduceIte, show (1 : Nat) ≠ 2 by decide] at heq; exact absurd heq hne_1_nd
        · omega,
      fun u hu => ?_, fun u hu => ?_⟩
    · constructor
      · rintro ⟨i, hi1, hi2, rfl⟩
        by_cases ei : i = 2
        · subst ei; simp [H1', D']
        · have : i = 1 := by omega
          subst this; simp only [H1', show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          rcases (hH1_iff (H1 1) hu).mp ⟨1, Nat.le_refl _, Nat.le_refl _, rfl⟩ with hL | hR
          · exact Or.inl hL
          · exact Or.inr (by simp [D', hne_1_nd, hR])
      · intro hor
        by_cases eu : u = nd
        · subst eu; exact ⟨2, by omega, Nat.le_refl _, by simp [H1']⟩
        · simp only [D', eu, ↓reduceIte] at hor
          obtain ⟨i, hi1, hi2, rfl⟩ := (hH1_iff u hu).mpr hor
          have : i = 1 := by omega
          subst this; exact ⟨1, Nat.le_refl _, by omega, by simp [H1']⟩
    · dsimp only [D'] at hu
      by_cases eu : u = nd
      · subst eu; exact ⟨hnd_lt3, hnd_f0⟩
      · simp only [eu, ↓reduceIte] at hu; exact hD_prop u hu

private theorem btLoop1_inv_finish {prog : Prog} {mS0 m1 mA mB mC mD mE mF : Mem} {os : OSState}
    {stBid : BlockId} {sblkS0 sblk1 sblkB sblkC sblkD sblkE : Block} {tk : TreeKind}
    {K0 k nd : Nat} {mc0 mc mc' : Int} {freq0 freq1 H1 : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal : Val}
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hsb1 : m1.blocks stBid = some sblk1) (hsbB : mB.blocks stBid = some sblkB)
    (hsbC : mC.blocks stBid = some sblkC) (hsbD : mD.blocks stBid = some sblkD) (hsbE : mE.blocks stBid = some sblkE)
    (hhl0_S0 : Sem.readVal prog.tags mS0 stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)))
    (hopt0_S0 : Sem.readVal prog.tags mS0 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0_S0 : Sem.readVal prog.tags mS0 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0_S0 : ∀ i < tk.elems, freq0 i < 65536 ∧ Sem.readVal prog.tags mS0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hst_por : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hst_prop_real : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ mS0.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags mS0 stB (Int64.ofNat (4 * i + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (hK0_le : K0 ≤ k) (hk_lt2 : k < 2) (hnd_el : nd < tk.elems) (hnd_Df : D nd = false)
    (hmc_inv : (k = 0 ∧ mc = -1) ∨ (1 ≤ k ∧ 0 ≤ mc ∧ mc < (tk.elems : Int) ∧ (2 ≤ k → 1 ≤ mc) ∧
       (∀ i, 1 ≤ i → i ≤ k → H1 i ≤ mc.toNat) ∧ (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = mc.toNat)))
    (hmc'_inv : 1 ≤ k + 1 ∧ 0 ≤ mc' ∧ mc' < (tk.elems : Int) ∧ (2 ≤ k + 1 → 1 ≤ mc') ∧
       (∀ i, 1 ≤ i → i ≤ k + 1 → (if i = k + 1 then nd else H1 i) ≤ mc'.toNat) ∧
       (∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ (if i = k + 1 then nd else H1 i) = mc'.toNat))
    (hH1'_inj : ∀ i i', 1 ≤ i → i ≤ k + 1 → 1 ≤ i' → i' ≤ k + 1 →
       (if i = k + 1 then nd else H1 i) = (if i' = k + 1 then nd else H1 i') → i = i')
    (hH1'_iff : ∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ (if i = k + 1 then nd else H1 i) = u) ↔
       (freq0 u ≠ 0 ∨ (if u = nd then true else D u) = true))
    (hD'_prop : ∀ u, (if u = nd then true else D u) = true → u < 3 ∧ freq0 u = 0)
    (hfreq1_def : ∀ u < tk.elems, freq1 u = if D u then 1 else freq0 u)
    (hbm_1 : BlkMut mS0 m1 stBid (BuildTreeModByte tk))
    (hbm_hl : BlkMut m1 mA stBid (fun i => 5300 ≤ i ∧ i < 5304))
    (hhl_A : Sem.readVal prog.tags mA stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))))
    (hbm_hp : BlkMut mA mB stBid (fun i => 3008 + 4 * (k + 1) ≤ i ∧ i < 3008 + 4 * (k + 1) + 4))
    (hrd_hp : Sem.readVal prog.tags mB stBid (Int64.ofNat (3008 + 4 * (k + 1))) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)))
    (hbm_fr : BlkMut mB mC stBid (fun i => tk.treeOff + 4 * nd ≤ i ∧ i < tk.treeOff + 4 * nd + 2))
    (hrd_fr : Sem.readVal prog.tags mC stBid (Int64.ofNat (tk.treeOff + 4 * nd)) (.int .u16) = some (.int .u16 1#16))
    (hbm_dp : BlkMut mC mD stBid (fun i => 5308 + 1 * nd ≤ i ∧ i < 5308 + 1 * nd + IntKind.u8.bytes))
    (hrd_dp : Sem.readVal prog.tags mD stBid (Int64.ofNat (5308 + 1 * nd)) (.int .u8) = some (.int .u8 0#8))
    (hbm_opt : BlkMut mD mE stBid (fun i => 5912 ≤ i ∧ i < 5920))
    (hrd_opt : Sem.readVal prog.tags mE stBid 5912 (.int .u64) = some (.int .u64 ((optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems) - 1#64)))
    (hbm_st : BlkMut mE mF stBid (fun off => 5920 ≤ off ∧ off < 5928))
    (hrd_st : Sem.readVal prog.tags mF stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if (if u = nd then true else D u) then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64)))
    (hhm_1 : Sem.readVal prog.tags m1 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH1_1 : ∀ i, 1 ≤ i → i ≤ k →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i))) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + H1 i)) (.int .u8) = some (.int .u8 0#8))
    (hzero_1 : ∀ u < tk.elems, freq1 u = 0 → Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfreq1_1 : ∀ i < tk.elems, freq1 i < 65536 ∧ Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq1 i))))
    (hfcdl_1 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_1 : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) :
    let s3 : SymState := {
      regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc')) (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)),
      stack := [], mem := mF, os := os }
    (btLoop1Ann prog).meas s3 < 2 - k ∧
    (btLoop1Ann prog).inv
      { regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef,
        stack := [], mem := mS0, os := os }
      ((btLoop1Ann prog).meas s3) s3 := by
  have htk_b := tk.bounds
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  let H1' : Nat → Nat := fun i => if i = k + 1 then nd else H1 i
  let D' : Nat → Bool := fun u => if u = nd then true else D u
  let freq1' : Nat → Nat := fun u => if D' u then 1 else freq0 u
  have hopt_eq : (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems) - 1#64 =
      optLen0 - rs64 (fun u => if D' u then 1#64 else 0#64) tk.elems := by
    rw [rs64_set_true (V := fun _ => 1#64) hnd_el hnd_Df]; bv_omega
  have hbm_1F := ((((hbm_hl.trans hbm_hp).trans hbm_fr).trans hbm_dp).trans hbm_opt).trans hbm_st
  obtain ⟨sblkA_hl, hsbA_hl, _⟩ := hbm_hl.blkRel sblk1 hsb1
  have hhl_F : Sem.readVal prog.tags mF stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits ((k + 1 : Nat) : Int))) :=
    (((((hbm_hp.trans hbm_fr).trans hbm_dp).trans hbm_opt).trans hbm_st).readVal_nat_unchanged (off := 5300)
      hsbA_hl (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhl_A
  intro s3
  have hmeas_F : (btLoop1Ann prog).meas s3 = 2 - (k + 1) := by
    change (match Sem.readVal prog.tags mF stBid 5300 (.int .i32) with
      | some (.int .i32 bvl) => 2 - bvl.toInt.toNat | _ => 0) = _
    rw [hhl_F]; dsimp only; rw [bv32_toNat_ofInt (by omega)]
  refine ⟨by rw [hmeas_F]; omega, stBid, sblkS0, tk, K0, k + 1, mc0, mc', freq0, freq1', H1', D',
    optLen0, staticLen0, stVal, _, rfl, rfl, rfl, by omega, by omega, hmeas_F,
    hst_por, hst_prop_real, rfl, rfl, hsbS0, hsrwS0, hsszS0, hsbaS0, hhl0_S0, hopt0_S0, hstat0_S0, hfreq0_S0,
    fun h2 => by omega, fun _ => by omega, Or.inr hmc'_inv, hH1'_inj, hH1'_iff, hD'_prop, fun _ _ => rfl,
    (hbm_1.trans hbm_1F).mono (fun _ hi => by
      rcases hi with h0 | (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact h0
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Nat.one_mul] at h4; omega, by simp only [Nat.one_mul, IntKind.bytes, IntKind.bits] at h4; omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))),
    hhl_F,
    (hbm_1F.readVal_nat_unchanged (off := 5304) hsb1 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhm_1,
    fun i hi1 hi2 => by
      by_cases ei : i = k + 1
      · subst ei; simp only [H1', ↓reduceIte]
        exact ⟨((((hbm_fr.trans hbm_dp).trans hbm_opt).trans hbm_st).readVal_nat_unchanged hsbB (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hrd_hp,
          ((hbm_opt.trans hbm_st).readVal_nat_unchanged hsbD (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (by simpa [Nat.one_mul] using hrd_dp)⟩
      · simp only [H1', ei, ↓reduceIte]
        have hhi := hH1_1 i hi1 (by omega)
        have hHi_el : H1 i < tk.elems := by rcases hmc_inv with ⟨rfl, _⟩ | ⟨_, _, _, _, hle, _⟩; omega; have := hle i hi1 (by omega); omega
        exact ⟨(hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhi.1,
          by
            by_cases end_eq : H1 i = nd
            · rw [end_eq]; exact ((hbm_opt.trans hbm_st).readVal_nat_unchanged hsbD (by omega) (by
                rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (by simpa [Nat.one_mul] using hrd_dp)
            · exact (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
                rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
                rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhi.2⟩,
    fun u hu hfz => by
      have hne_u : u ≠ nd := by intro he; subst he; simp [freq1', D'] at hfz
      have hf1z : freq1 u = 0 := by rw [hfreq1_def u hu]; simpa [freq1', D', hne_u] using hfz
      exact (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hzero_1 u hu hf1z),
    fun u hu => by
      by_cases eu : u = nd
      · subst eu; simp only [freq1', D', ↓reduceIte]
        exact ⟨by decide, (((hbm_dp.trans hbm_opt).trans hbm_st).readVal_nat_unchanged hsbC (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hrd_fr⟩
      · simp only [freq1', D', eu, ↓reduceIte, ← hfreq1_def u hu]
        exact ⟨(hfreq1_1 u hu).1, (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hfreq1_1 u hu).2⟩,
    fun i hi => by
      obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hfcdl_1 i hi
      refine ⟨if i = nd then 1#16 else fc0, dl0, ?_,
        (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hdl0⟩
      by_cases ei : i = nd
      · subst ei; simp only [↓reduceIte]
        exact (((hbm_dp.trans hbm_opt).trans hbm_st).readVal_nat_unchanged hsbC (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hrd_fr
      · simp only [ei, ↓reduceIte]
        exact (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hfc0,
    fun i hi => by
      by_cases ei : i = nd
      · subst ei; exact ⟨0#8, ((hbm_opt.trans hbm_st).readVal_nat_unchanged hsbD (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (by simpa [Nat.one_mul] using hrd_dp)⟩
      · obtain ⟨dv, hdv⟩ := hdep_1 i hi
        exact ⟨dv, (hbm_1F.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj (((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hdv⟩,
    hopt_eq ▸ (hbm_st.readVal_nat_unchanged (off := 5912) hsbE (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hrd_opt,
    hrd_st⟩

private theorem buildTree_loop1_body_vc {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblkS0 : Block} {tk : TreeKind}
    {K0 k : Nat} {mc0 mc : Int} {freq0 freq1 H1 : Nat → Nat} {D : Nat → Bool}
    {optLen0 staticLen0 : BitVec 64} {stVal r_node : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hhl0_S0 : Sem.readVal prog.tags mS0 stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)))
    (hopt0_S0 : Sem.readVal prog.tags mS0 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0_S0 : Sem.readVal prog.tags mS0 stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0_S0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hst_por : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hst_prop_real : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ mS0.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags mS0 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (hK0_le : K0 ≤ k) (hk_lt2 : k < 2)
    (hmc_inv : (k = 0 ∧ mc = -1) ∨
      (1 ≤ k ∧ 0 ≤ mc ∧ mc < (tk.elems : Int) ∧ (2 ≤ k → 1 ≤ mc) ∧
       (∀ i, 1 ≤ i → i ≤ k → H1 i ≤ mc.toNat) ∧
       (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = mc.toNat)))
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ k → 1 ≤ i' → i' ≤ k → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ k ∧ H1 i = u) ↔ (freq0 u ≠ 0 ∨ D u = true))
    (hD_prop : ∀ u, D u = true → u < 3 ∧ freq0 u = 0)
    (hfreq1_def : ∀ u < tk.elems, freq1 u = if D u then 1 else freq0 u)
    (hbm_1 : BlkMut mS0 m1 stBid (BuildTreeModByte tk))
    (hhl_1 : Sem.readVal prog.tags m1 stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)))
    (hhm_1 : Sem.readVal prog.tags m1 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH1_1 : ∀ i, 1 ≤ i → i ≤ k →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i))) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + H1 i)) (.int .u8) =
        some (.int .u8 0#8))
    (hzero_1 : ∀ u < tk.elems, freq1 u = 0 →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq1_1 : ∀ i < tk.elems, freq1 i < 65536 ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq1 i))))
    (hfcdl_1 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_1 : ∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hopt_1 : Sem.readVal prog.tags m1 stBid 5912 (.int .u64) =
      some (.int .u64 (optLen0 - rs64 (fun u => if D u then 1#64 else 0#64) tk.elems)))
    (hstat_1 : Sem.readVal prog.tags m1 stBid 5920 (.int .u64) =
      some (.int .u64 (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64))) :
    match annStmtAt (buildTreeStmts prog) 8 with
    | .whileLoop _ body Inv meas =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let s0 : SymState := {
        regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef,
        stack := [], mem := mS0, os := os }
      vcStmtGen true prog zlibPointerConfig contracts gEnv .void
        { normal := fun s3 => meas s3 < 2 - k ∧ Inv s0 (meas s3) s3,
          onBreak := ob,
          onContinue := fun s3 => meas s3 < 2 - k ∧ Inv s0 (meas s3) s3,
          onReturn := oret, onGoto := og }
        { regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
            .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc)) r_node,
          stack := [], mem := m1, os := os }
        body
    | _ => True := by
  have htk_b := tk.bounds
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_ctc : sizeofTy prog.tags ctDataConstTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_u8 : sizeofTy prog.tags (.typedef "uch" (.int .u8)) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  obtain ⟨hnd_lt3, hnd_el, hmc_lo, hmc_hi, hmc'_0, hmc'_el, hnd_f0, hnd_Df,
    hmc'_inv, hH1'_inj, hH1'_iff, hD'_prop⟩ :=
    btLoop1_pure_step hk_lt2 hmc_inv hH1_inj hH1_iff hD_prop
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm_1.blkRel sblkS0 hsbS0
  have hsrw1 : sblk1.perm = .rw := hmeta1.permEq.symm.trans hsrwS0
  have hssz1 : 5968 ≤ sblk1.size := by rw [hmeta1.sizeEq]; exact hsszS0
  have hsba1 : sblk1.baseAddr.toNat % 8 = 0 := by rw [hmeta1.baseAddrEq]; exact hsbaS0
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, annStmtAt]
  intro ob oret og
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_heap_preInc_cond (k := k) (mc := mc) (oldNd := r_node)
    h.prog_tags_eq rfl rfl rfl (fun _ => rfl) hsb1 hsrw1 hssz1 hsba1 hk_lt2 hmc_lo hmc_hi hhl_1 ?_
  intro mA mB nd mc' _ hnd_eq hmc'_eq hbm_hl hhl_A hbm_hp hrd_hp
  subst hnd_eq hmc'_eq
  dsimp only
  let nd : Nat := if mc < 2 then (mc + 1).toNat else 0
  let mc' : Int := if mc < 2 then mc + 1 else mc
  have hrs_1 : ((buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
      .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc)) r_node).set "max_code"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits mc')) (.int .i32)).set "node"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)) (.int .i32) =
    buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
      .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc'))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits nd)) := rfl
  rw [hrs_1]
  obtain ⟨sblkB, hsbB, hmetaB, _⟩ := (hbm_hl.trans hbm_hp).blkRel sblk1 hsb1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_ctData_write_eq (baseOff := tk.treeOff) (idx := nd) (foff := 0) (v := 1#16)
    h.prog_tags_eq rfl hsz_ct hsbB (hmetaB.permEq.symm.trans hsrw1)
    (by rw [hmetaB.baseAddrEq]; omega) htk_b.2.2.2.1
    (by rw [hmetaB.sizeEq]; omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
  intro mC hbm_fr hrd_fr
  dsimp only
  obtain ⟨sblkC, hsbC, hmetaC, _⟩ := hbm_fr.blkRel sblkB hsbB
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_arr_write_int (baseOff := 5308) (elemSz := 1) (idx := nd)
    (el := .typedef "uch" (.int .u8)) (k := .u8) (v := 0#8)
    rfl rfl hsz_u8 rfl hsbC (hmetaC.permEq.symm.trans (hmetaB.permEq.symm.trans hsrw1))
    (by rw [hmetaC.baseAddrEq, hmetaB.baseAddrEq]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by rw [hmetaC.sizeEq, hmetaB.sizeEq]; omega) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq rfl hsbC fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
  intro mD hbm_dp hrd_dp
  dsimp only
  obtain ⟨sblkD, hsbD, hmetaD, _⟩ := hbm_dp.blkRel sblkC hsbC
  have hbm_1D := ((hbm_hl.trans hbm_hp).trans hbm_fr).trans hbm_dp
  have hopt_D : Sem.readVal prog.tags mD stBid 5912 (.int .u64) = _ :=
    (hbm_1D.readVal_nat_unchanged (off := 5912) hsb1 (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
      rintro j hj (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hopt_1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_stField_dec_u64 h.prog_tags_eq rfl hsbD
    (hmetaD.permEq.symm.trans (hmetaC.permEq.symm.trans (hmetaB.permEq.symm.trans hsrw1)))
    (by rw [hmetaD.sizeEq, hmetaC.sizeEq, hmetaB.sizeEq]; exact hssz1)
    (by rw [hmetaD.baseAddrEq, hmetaC.baseAddrEq, hmetaB.baseAddrEq]; exact hsba1)
    fd_opt_len rfl rfl (by decide) (by decide) hopt_D ?_
  intro mE hbm_opt hrd_opt
  dsimp only at hbm_opt hrd_opt ⊢
  obtain ⟨sblkE, hsbE, hmetaE, _⟩ := hbm_opt.blkRel sblkD hsbD
  have hbm_1E := hbm_1D.trans hbm_opt
  let D' : Nat → Bool := fun u => if u = nd then true else D u
  have hfinish := fun (mF : Mem)
      (hbm_st : BlkMut mE mF stBid (fun off => 5920 ≤ off ∧ off < 5928))
      (hrd_st : Sem.readVal prog.tags mF stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 - if tk.hasStatic then
          rs64 (fun u => if D' u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64))) =>
    btLoop1_inv_finish (os := os) (mc0 := mc0) (stVal := stVal)
      hsbS0 hsrwS0 hsszS0 hsbaS0 hsb1 hsbB hsbC hsbD hsbE hhl0_S0 hopt0_S0 hstat0_S0 hfreq0_S0
      hst_por hst_prop_real hK0_le hk_lt2 hnd_el hnd_Df hmc_inv hmc'_inv hH1'_inj hH1'_iff hD'_prop hfreq1_def
      hbm_1 hbm_hl hhl_A hbm_hp hrd_hp hbm_fr hrd_fr hbm_dp hrd_dp hbm_opt hrd_opt hbm_st hrd_st
      hhm_1 hH1_1 hzero_1 hfreq1_1 hfcdl_1 hdep_1
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine vcR_var rfl (by decide) (by rcases hst_por with rfl | ⟨_, _, rfl⟩ <;> intro hc <;> cases hc) ?_
  cases hhs : tk.hasStatic
  · rw [hhs] at hst_prop_real; subst hst_prop_real
    dsimp only [vcTruthy]
    refine ⟨fun hc => False.elim hc, fun _ => ?_⟩
    simp only [SymState.exitBlock,
      show ∀ a b c d e f g, (buildTreeRegs a b c d e f g).length = 9 from fun _ _ _ _ _ _ _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have hst_E : Sem.readVal prog.tags mE stBid 5920 (.int .u64) =
        some (.int .u64 (staticLen0 - if tk.hasStatic then
          rs64 (fun u => if D' u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64)) := by
      have h0 := (hbm_1E.readVal_nat_unchanged (off := 5920) hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hstat_1
      have heq0 : (if tk.hasStatic then rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) =
          (if tk.hasStatic then rs64 (fun u => if D' u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) := by
        simp [hhs]
      exact heq0 ▸ h0
    exact hfinish mE ((BlkMut.refl mE stBid).mono (fun _ hc => False.elim hc)) hst_E
  · rw [hhs] at hst_prop_real
    rcases hst_prop_real with ⟨stB, stBlk, rfl, hstb0, hst_ro, hst_sz, hst_rd⟩
    dsimp only [vcTruthy]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc trivial)⟩
    have hne_st : stB ≠ stBid := fun heq => by
      subst heq; rw [hsbS0, Option.some.injEq] at hstb0; subst hstb0; rw [hsrwS0] at hst_ro; cases hst_ro
    have hstbE : mE.blocks stB = some stBlk := ((hbm_1.trans hbm_1E).otherEq stB hne_st).trans hstb0
    have hst_rdE : Sem.readVal prog.tags mE stB (Int64.ofNat (4 * nd + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn nd))) :=
      (readVal_eq_of_blocks_eq prog.tags ((hbm_1.trans hbm_1E).otherEq stB hne_st) _ _).trans (hst_rd nd hnd_el)
    have hstat_E : Sem.readVal prog.tags mE stBid 5920 (.int .u64) = _ :=
      (hbm_1E.readVal_nat_unchanged (off := 5920) hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hstat_1
    rw [vcStmtGen_expr_mk]
    refine vcD_stField_addSub_u64 (delta := BitVec.ofNat 64 (tk.staticLenFn nd))
      h.prog_tags_eq (Or.inr ⟨rfl, rfl⟩) rfl hsbE
      (hmetaE.permEq.symm.trans (hmetaD.permEq.symm.trans (hmetaC.permEq.symm.trans (hmetaB.permEq.symm.trans hsrw1))))
      (by rw [hmetaE.sizeEq, hmetaD.sizeEq, hmetaC.sizeEq, hmetaB.sizeEq]; exact hssz1)
      (by rw [hmetaE.baseAddrEq, hmetaD.baseAddrEq, hmetaC.baseAddrEq, hmetaB.baseAddrEq]; exact hsba1)
      fd_static_len rfl rfl (by decide) (by decide) hstat_E
      (TreesBuild.vcExprR_ctData_read (baseOff := 0) (idx := nd) (el := ctDataConstTy) h.prog_tags_eq rfl hsz_ctc hstbE
        (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
        (by simpa [Nat.zero_add] using hst_rdE)
        ⟨rfl, rfl, rfl, rfl, .u16, _, rfl, rfl,
          by simp [valIntNum, show IntKind.u16.signed = false from rfl,
               Nat.mod_eq_of_lt (by have := tk.staticLen_le hnd_el; dsimp only [nd]; omega : tk.staticLenFn nd < 65536),
               BitVec.ofInt_natCast]⟩) ?_
    intro mF hbm_st hrd_st
    dsimp only at hbm_st hrd_st
    simp only [SymState.exitBlock,
      show ∀ a b c d e f g, (buildTreeRegs a b c d e f g).length = 9 from fun _ _ _ _ _ _ _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have heq_st : (staticLen0 - if tk.hasStatic then
          rs64 (fun u => if D u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) -
        BitVec.ofNat 64 (tk.staticLenFn nd) =
      (staticLen0 - if tk.hasStatic then
        rs64 (fun u => if D' u then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) := by
      simp only [hhs, ↓reduceIte]
      rw [rs64_set_true (V := fun u => BitVec.ofNat 64 (tk.staticLenFn u)) hnd_el hnd_Df]
      dsimp only [nd]; bv_omega
    exact hfinish mF hbm_st (heq_st ▸ hrd_st)

private theorem buildTree_loop1_vc {prog : Prog} {gEnv : Env} {m0 m mL0 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblk sblkL0 : Block} {tk : TreeKind}
    {K0 : Nat} {mc0 : Int} {freq0 H0 : Nat → Nat}
    {optLen0 staticLen0 : BitVec 64} {stVal : Val} {r0Len : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fpq : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog))
    (fgb : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_bitlen (GenBitlenPre prog) (GenBitlenPost prog))
    (fgc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog))
    (hctr_pq : contracts "pqdownheap" = some fpq.spec.toCallContract)
    (hctr_gb : contracts "gen_bitlen" = some fgb.spec.toCallContract)
    (hctr_gc : contracts "gen_codes" = some fgc.spec.toCallContract)
    (hsb0 : m.blocks stBid = some sblk) (hsrw0 : sblk.perm = .rw)
    (hsbL0 : mL0.blocks stBid = some sblkL0) (hsrwL0 : sblkL0.perm = .rw)
    (hsszL0 : 5968 ≤ sblkL0.size) (hsbaL0 : sblkL0.baseAddr.toNat % 8 = 0)
    (htd0 : TreeDescMemOk prog m stBid tk)
    (hst_por : stVal = .null ∨ ∃ b off, stVal = .ptr b off)
    (hst_prop : match tk.hasStatic with
      | false => stVal = .null
      | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ mL0.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
          4 * tk.elems ≤ stBlk.size ∧
          ∀ i < tk.elems, Sem.readVal prog.tags mL0 stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i))))
    (hopt0 : Sem.readVal prog.tags m stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat0 : Sem.readVal prog.tags m stBid 5920 (.int .u64) = some (.int .u64 staticLen0))
    (hfreq0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hK0_le : K0 ≤ tk.elems)
    (hmc0_inv : (K0 = 0 ∧ mc0 = -1) ∨
      (1 ≤ K0 ∧ 0 ≤ mc0 ∧ mc0 < (tk.elems : Int) ∧ (2 ≤ K0 → 1 ≤ mc0) ∧
       (∀ i, 1 ≤ i → i ≤ K0 → H0 i ≤ mc0.toNat) ∧
       (∃ i, 1 ≤ i ∧ i ≤ K0 ∧ H0 i = mc0.toNat)))
    (hH0_inj : ∀ i i', 1 ≤ i → i ≤ K0 → 1 ≤ i' → i' ≤ K0 → H0 i = H0 i' → i = i')
    (hH0_iff : ∀ u < tk.elems, (∃ i, 1 ≤ i ∧ i ≤ K0 ∧ H0 i = u) ↔ freq0 u ≠ 0)
    (hbm0_L0 : BlkMut m mL0 stBid (BuildTreeModByte tk))
    (hhl_L0 : Sem.readVal prog.tags mL0 stBid 5300 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)))
    (hhm_L0 : Sem.readVal prog.tags mL0 stBid 5304 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH0_L0 : ∀ i, 1 ≤ i → i ≤ K0 →
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i))) ∧
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (5308 + H0 i)) (.int .u8) =
        some (.int .u8 0#8))
    (hzero_L0 : ∀ u < tk.elems, freq0 u = 0 →
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) =
        some (.int .u16 0#16))
    (hfreq0_L0 : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hfcdl_L0 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_L0 : ∀ i < 573, ∃ dv : BitVec 8,
      Sem.readVal prog.tags mL0 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv))
    (hopt_L0 : Sem.readVal prog.tags mL0 stBid 5912 (.int .u64) = some (.int .u64 optLen0))
    (hstat_L0 : Sem.readVal prog.tags mL0 stBid 5920 (.int .u64) = some (.int .u64 staticLen0)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
      { normal := fun s' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] .void
          (s'.exitBlock r0Len 0).exitFn (s'.exitBlock r0Len 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os' }
      { regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef,
        stack := [], mem := mL0, os := os }
      ((buildTreeStmts prog).drop 8) := by
  have htk_b := tk.bounds
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  dsimp only
  have hrs64_z : ∀ (F : Nat → BitVec 64) n, (∀ i < n, F i = 0#64) → rs64 F n = 0#64 := by
    intro F n hF
    induction n with
    | zero => rfl
    | succ n ih => rw [rs64_succ, ih (fun i hi => hF i (by omega)), hF n (by omega)]; rfl
  constructor
  · refine ⟨stBid, sblkL0, tk, K0, K0, mc0, mc0, freq0, freq0, H0, fun _ => false,
      optLen0, staticLen0, stVal, .undef, rfl, rfl, rfl, Nat.le_refl _, hK0_le,
      by change (match Sem.readVal prog.tags mL0 stBid 5300 (.int .i32) with
           | some (.int .i32 bvl) => 2 - bvl.toInt.toNat | _ => 0) = _
         rw [hhl_L0]; dsimp only; rw [bv32_toNat_ofInt (by omega)],
      hst_por, hst_prop, rfl, rfl, hsbL0, hsrwL0, hsszL0, hsbaL0, hhl_L0, hopt_L0, hstat_L0, hfreq0_L0,
      fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun hlt => by omega, hmc0_inv, hH0_inj,
      fun u hu => by simp [hH0_iff u hu], fun _ hc => Bool.noConfusion hc, fun _ _ => rfl,
      (BlkMut.refl mL0 stBid).mono (fun _ hc => False.elim hc),
      hhl_L0, hhm_L0, hH0_L0, hzero_L0, hfreq0_L0, hfcdl_L0, hdep_L0,
      by
        change Sem.readVal prog.tags mL0 stBid 5912 (.int .u64) =
          some (.int .u64 (optLen0 - rs64 (fun u => if false = true then 1#64 else 0#64) tk.elems))
        rw [hrs64_z (fun u => if false = true then 1#64 else 0#64) tk.elems (fun _ _ => rfl), BitVec.sub_zero]
        exact hopt_L0,
      by
        change Sem.readVal prog.tags mL0 stBid 5920 (.int .u64) =
          some (.int .u64 (staticLen0 -
            if tk.hasStatic = true then
              rs64 (fun u => if false = true then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems
            else 0#64))
        have hstz : (if tk.hasStatic = true then rs64 (fun u => if false = true then BitVec.ofNat 64 (tk.staticLenFn u) else 0#64) tk.elems else 0#64) = 0#64 := by
          cases tk.hasStatic
          · rfl
          · exact hrs64_z _ _ (fun _ _ => rfl)
        rw [hstz, BitVec.sub_zero]; exact hstat_L0⟩
  · intro meas1 s1_1 hinv1
    rcases hinv1 with ⟨stBid1, sblk1, tk1, K0_1, k, mc0_1, mc, freq0_1, freq1, H1, D,
      opt1, stat1, stVal1, r_nd1, hstk1, _, hos1, hK0_k, hk_le, hmeas1,
      hst_por1, hst_prop1, hr0_1, hr1_1, hsb1, hsrw1, hssz1, hsba1,
      hhl0_1, hopt0_1, hstat0_1, hfr0_1, hK0_ge2, hK0_lt2, hmc_inv, hH1_inj, hH1_iff, hD_prop, hfreq1_def,
      hbm_1, hhl_1, hhm_1, hH1_1, hzero_1, hfreq1_1, hfcdl_1, hdep_1, hopt_1, hstat_1⟩
    have ⟨hst_eq, htk_eq, hsv_eq, _, _, hmc0_bv, _⟩ := buildTreeRegs_inj hr0_1.symm
    subst stBid1 tk1 stVal1
    have hK0_eq : K0_1 = K0 := by
      have heq := hhl0_1.symm.trans hhl_L0; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by have := Nat.le_trans hK0_k hk_le; omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst K0_1
    rw [hsbL0, Option.some.injEq] at hsb1; subst sblk1
    have hopt_eq0 : opt1 = optLen0 := by have heq := hopt0_1.symm.trans hopt_L0; injection heq with hv; injection hv
    have hstat_eq0 : stat1 = staticLen0 := by have heq := hstat0_1.symm.trans hstat_L0; injection heq with hv; injection hv
    subst opt1 stat1
    have hfr0_eq : ∀ i < tk.elems, freq0_1 i = freq0 i := by
      intro i hi
      have heq := (hfr0_1 i hi).2.symm.trans (hfreq0_L0 i hi).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hfr0_1 i hi).1, Nat.mod_eq_of_lt (hfreq0_L0 i hi).1] at htn; exact htn
    rcases s1_1 with ⟨r1_1, stk1_1, m1_1, os1_1⟩
    dsimp only at hstk1 hos1 hr1_1 hbm_1 hhl_1 hhm_1 hH1_1 hzero_1 hfreq1_1 hfcdl_1 hdep_1 hopt_1 hstat_1
    subst stk1_1; subst os1_1; subst r1_1
    obtain ⟨sblk1_1, hsb1_1, hmeta1_1, _⟩ := hbm_1.blkRel sblkL0 hsbL0
    rw [vcExprR_binary_mk]
    refine vcExprR_stField_read h.prog_tags_eq rfl hsb1_1 fd_heap_len (fun _ _ hc => by cases hc) (by decide) hhl_1 ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := k) (b := 2) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hk_lt2 : k < 2
    · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hbody := buildTree_loop1_body_vc (contracts := contracts) (gEnv := gEnv) (os := os)
        (mc0 := mc0) (stVal := stVal) (r_node := r_nd1)
        h hsbL0 hsrwL0 hsszL0 hsbaL0 hhl_L0 hopt_L0 hstat_L0 hfr0_1 hst_por1 hst_prop1
        hK0_k hk_lt2 hmc_inv hH1_inj hH1_iff hD_prop hfreq1_def
        hbm_1 hhl_1 hhm_1 hH1_1 hzero_1 hfreq1_1 hfcdl_1 hdep_1 hopt_1 hstat_1
      dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
        List.any, List.contains, List.elem, Bool.or, annStmtAt] at hbody
      simp only [↓reduceIte]
      rw [hmeas1]
      exact hbody _ _ _
    · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hk2 : 2 ≤ k := by omega
      rcases hmc_inv with ⟨rfl, _⟩ | ⟨_, hmc0_ge, hmc_lt_el, hmc_ge1, hH1_le_mc, _⟩
      · omega
      let maxCode : Nat := mc.toNat
      have hmc_cast : (maxCode : Int) = mc := by omega
      have hmc1 : 1 ≤ maxCode := by have := hmc_ge1 hk2; omega
      have hmc_lt : maxCode < tk.elems := by omega
      have hl2 := buildTree_loop2_vc (os := os) (K := k) (maxCode := maxCode) (freq0 := freq0) (freq1 := freq1)
        (H1 := H1) (D := D) (stVal := stVal) (r_nd0 := r_nd1) (r0Len := r0Len)
        h userExt fpq fgb fgc hctr_pq hctr_gb hctr_gc hsb0 hsrw0 hsb1_1
        (hmeta1_1.permEq.symm.trans hsrwL0) (by rw [hmeta1_1.sizeEq]; exact hsszL0)
        (by rw [hmeta1_1.baseAddrEq]; exact hsbaL0)
        htd0 hopt0 hstat0 hfreq0 hk2 hk_le hmc1 hmc_lt hH1_inj
        (fun u => by
          constructor
          · rintro ⟨i, hi1, hi2, rfl⟩
            have hle := hH1_le_mc i hi1 hi2
            have hor := (hH1_iff (H1 i) (by omega)).mp ⟨i, hi1, hi2, rfl⟩
            refine ⟨hle, ?_⟩
            rw [hfreq1_def (H1 i) (by omega)]
            cases hDi : D (H1 i)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hor with hnz | hd
              · exact hnz
              · rw [hDi] at hd; cases hd
            · simp
          · rintro ⟨hle, hnz⟩
            refine (hH1_iff u (by omega)).mpr ?_
            rw [hfreq1_def u (by omega)] at hnz
            cases hDu : D u
            · simp only [hDu, Bool.false_eq_true, ↓reduceIte] at hnz; exact Or.inl hnz
            · exact Or.inr rfl)
        (fun i hi => (hfreq1_def i hi).trans (by rw [hfr0_eq i hi]))
        (fun i hi hDi => by
          have ⟨hi3, hf0z⟩ := hD_prop i hDi
          obtain ⟨j, hj1, hj2, rfl⟩ := (hH1_iff i hi).mpr (Or.inr hDi)
          exact ⟨hH1_le_mc j hj1 hj2, hi3, (hfr0_eq _ hi).symm.trans hf0z⟩)
        (fun i hgt hlt => by
          have hnot : ¬ (freq0_1 i ≠ 0 ∨ D i = true) := by
            rw [← hH1_iff i hlt]; rintro ⟨j, hj1, hj2, rfl⟩; have := hH1_le_mc j hj1 hj2; omega
          exact ⟨(hfr0_eq i hlt).symm.trans (Classical.not_not.mp (fun hnz => hnot (Or.inl hnz))),
            Bool.eq_false_iff.mpr (fun hd => hnot (Or.inr hd))⟩)
        (fun ⟨i, _, hDi⟩ => by
          by_cases h2 : 2 ≤ K0
          · have hd0 := (hK0_ge2 h2).2.2 i; rw [hd0] at hDi; cases hDi
          · have := hK0_lt2 (by omega); omega)
        ((hbm0_L0.trans hbm_1).mono (fun _ hi => hi.elim id id)) hhl_1 hhm_1
        (fun i hi1 hi2 => (hH1_1 i hi1 hi2).1) hzero_1 hfreq1_1 hfcdl_1 hdep_1 hopt_1 hstat_1
      dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
        List.any, List.contains, List.elem, Bool.or, List.drop] at hl2
      rw [← hmc_cast]
      exact hl2

/-! ## 2. Loop 0 (`for (n = 0; n < elems; n++)`) & `buildTree_vcFn` -/

private theorem buildTree_loop0_body_vc {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblkS0 : Block} {tk : TreeKind}
    {n K0 : Nat} {mc0 : Int} {freq0 H0 : Nat → Nat} {stVal : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hfreq0_S0 : ∀ i < tk.elems, freq0 i < 65536 ∧ Sem.readVal prog.tags mS0 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hn_lt : n < tk.elems) (hK0_le : K0 ≤ n)
    (hmc0_inv : (K0 = 0 ∧ mc0 = -1) ∨ (1 ≤ K0 ∧ 0 ≤ mc0 ∧ mc0 < (n : Int) ∧ H0 K0 = mc0.toNat ∧ (∀ i, 1 ≤ i → i ≤ K0 → H0 i ≤ mc0.toNat)))
    (hH0_lt : ∀ i, 1 ≤ i → i ≤ K0 → H0 i < n) (hH0_mono : ∀ i i', 1 ≤ i → i < i' → i' ≤ K0 → H0 i < H0 i')
    (hH0_iff : ∀ u < n, (∃ i, 1 ≤ i ∧ i ≤ K0 ∧ H0 i = u) ↔ freq0 u ≠ 0)
    (hbm_1 : BlkMut mS0 m1 stBid (fun off => (tk.treeOff ≤ off ∧ off < tk.treeOff + 4 * tk.treeCap) ∨ (2976 ≤ off ∧ off < 5881)))
    (hhl_1 : Sem.readVal prog.tags m1 stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits K0)))
    (hhm_1 : Sem.readVal prog.tags m1 stBid 5304 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 573)))
    (hH0_1 : ∀ i, 1 ≤ i → i ≤ K0 →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i))) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + H0 i)) (.int .u8) = some (.int .u8 0#8))
    (hzero_1 : ∀ u < n, freq0 u = 0 → Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * u + 2)) (.int .u16) = some (.int .u16 0#16))
    (hfreq0_1 : ∀ i < tk.elems, Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 (freq0 i))))
    (hfcdl_1 : ∀ i < tk.treeCap, ∃ fc dl : BitVec 16,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdep_1 : ∀ i < 573, ∃ dv : BitVec 8, Sem.readVal prog.tags m1 stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 dv)) :
    match annStmtAt (buildTreeStmts prog) 7 with
    | .forLoop _ _ step body Inv meas =>
      ∀ (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop),
      let s0 : SymState := {
        regs := buildTreeRegs stBid tk stVal .undef .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef,
        stack := [], mem := mS0, os := os }
      let stepK : SymState → Prop := fun s2 =>
        match step with
        | some st => vcExprDiscard prog zlibPointerConfig contracts gEnv s2 [] [] st
            fun s3 _ _ => meas s3 < tk.elems - n ∧ Inv s0 (meas s3) s3
        | none => meas s2 < tk.elems - n ∧ Inv s0 (meas s2) s2
      vcStmtGen true prog zlibPointerConfig contracts gEnv .void
        { normal := stepK, onBreak := ob, onContinue := stepK, onReturn := oret, onGoto := og }
        { regs := buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
            .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef,
          stack := [], mem := m1, os := os }
        body
    | _ => True := by
  have htk_b := tk.bounds
  have hcap_eq : tk.treeCap = 2 * tk.elems + 1 := rfl
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_u8 : sizeofTy prog.tags (.typedef "uch" (.int .u8)) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm_1.blkRel sblkS0 hsbS0
  have hsrw1 : sblk1.perm = .rw := hmeta1.permEq.symm.trans hsrwS0
  have hssz1 : 5968 ≤ sblk1.size := by rw [hmeta1.sizeEq]; exact hsszS0
  have hsba1 : sblk1.baseAddr.toNat % 8 = 0 := by rw [hmeta1.baseAddrEq]; exact hsbaS0
  dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
    List.any, List.contains, List.elem, Bool.or, annStmtAt]
  intro ob oret og
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine TreesBuild.vcExprR_ctData_read (baseOff := tk.treeOff) (idx := n) (el := ctDataCTy)
    h.prog_tags_eq rfl hsz_ct hsb1 (by omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
    (hfreq0_1 n hn_lt) ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := freq0 n) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (u16_valIntNum (hfreq0_S0 n hn_lt).1) (by decide) (by have := (hfreq0_S0 n hn_lt).1; omega) (by decide) ?_
  by_cases hnz : freq0 n ≠ 0
  · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_heap_preInc_assignVar (k := K0) (n := n)
      h.prog_tags_eq rfl rfl rfl hsb1 hsrw1 hssz1 hsba1 (by omega) (by omega) hhl_1 ?_
    intro mA mB hbm_hl hhl_A hbm_hp hrd_hp
    dsimp only
    have hrs_mc : (buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef).set "max_code"
        (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) (.int .i32) =
      buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) .undef := rfl
    rw [hrs_mc, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    obtain ⟨sblkB, hsbB, hmetaB, _⟩ := (hbm_hl.trans hbm_hp).blkRel sblk1 hsb1
    refine vcExprDiscard_arr_write_int (baseOff := 5308) (elemSz := 1) (idx := n)
      (el := .typedef "uch" (.int .u8)) (k := .u8) (v := 0#8)
      rfl rfl hsz_u8 rfl hsbB (hmetaB.permEq.symm.trans hsrw1)
      (by rw [hmetaB.baseAddrEq]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by rw [hmetaB.sizeEq]; omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsbB fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
    intro mC hbm_dp hrd_dp
    simp only [SymState.exitBlock,
      show ∀ a b c d e f g, (buildTreeRegs a b c d e f g).length = 9 from fun _ _ _ _ _ _ _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only
    have hrs_n : (buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) .undef).set "n"
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int))) (.int .i32) =
      buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) .undef := rfl
    rw [hrs_n]
    let H0' : Nat → Nat := fun i => if i = K0 + 1 then n else H0 i
    obtain ⟨sblkA_hl, hsbA_hl, _⟩ := hbm_hl.blkRel sblk1 hsb1
    have hbm_1C := (hbm_hl.trans hbm_hp).trans hbm_dp
    have hmeas_C : (btLoop0Ann prog).meas {
        regs := buildTreeRegs stBid tk stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) .undef
        stack := [], mem := mC, os := os } =
        tk.elems - (n + 1) := by
      change (BitVec.ofInt IntKind.i32.bits tk.elems).toInt.toNat -
        (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = _
      rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]
    refine ⟨by rw [hmeas_C]; omega, stBid, sblkS0, tk, n + 1, K0 + 1, n, freq0, H0', stVal,
      rfl, rfl, rfl, by omega, hmeas_C, by omega, rfl, rfl, hsbS0, hsrwS0, hsszS0, hsbaS0, hfreq0_S0,
      Or.inr ⟨by omega, by omega, by omega, by simp [H0'], fun i hi1 hi2 => by
        by_cases ei : i = K0 + 1
        · subst ei; simp [H0']
        · have := hH0_lt i hi1 (by omega); simp only [H0', ei, ↓reduceIte]; omega⟩,
      fun i hi1 hi2 => by
        by_cases ei : i = K0 + 1
        · subst ei; simp only [H0', ↓reduceIte]; omega
        · have := hH0_lt i hi1 (by omega); simp only [H0', ei, ↓reduceIte]; omega,
      fun i i' hi1 hlt_i hi2 => by
        by_cases ei' : i' = K0 + 1
        · subst ei'; simp only [H0', show i ≠ K0 + 1 by omega, ↓reduceIte]; exact hH0_lt i hi1 (by omega)
        · simp only [H0', show i ≠ K0 + 1 by omega, ei', ↓reduceIte]; exact hH0_mono i i' hi1 hlt_i (by omega),
      fun u hu => by
        by_cases eu : u = n
        · subst eu; simp only [hnz, ne_eq, not_false_eq_true, iff_true]
          exact ⟨K0 + 1, by omega, Nat.le_refl _, by simp [H0']⟩
        · have hu_lt : u < n := by omega
          rw [← hH0_iff u hu_lt]
          constructor
          · rintro ⟨i, hi1, hi2, rfl⟩
            by_cases ei : i = K0 + 1
            · subst ei; simp [H0'] at eu
            · simp only [H0', ei, ↓reduceIte]; exact ⟨i, hi1, by omega, rfl⟩
          · rintro ⟨i, hi1, hi2, rfl⟩
            exact ⟨i, hi1, by omega, by simp [H0', show i ≠ K0 + 1 by omega]⟩,
      (hbm_1.trans hbm_1C).mono (fun _ hi => by
        rcases hi with h0 | ((h1 | h2) | h3)
        · exact h0
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by simp only [Nat.one_mul] at h3; omega, by simp only [Nat.one_mul, IntKind.bytes, IntKind.bits] at h3; omega⟩),
      ((hbm_hp.trans hbm_dp).readVal_nat_unchanged (off := 5300) hsbA_hl
        (by omega) (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
                       rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hhl_A,
      (hbm_1C.readVal_nat_unchanged (off := 5304) hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhm_1,
      fun i hi1 hi2 => by
        by_cases ei : i = K0 + 1
        · subst ei; simp only [H0', ↓reduceIte]
          exact ⟨(hbm_dp.readVal_nat_unchanged hsbB (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]; intro j hj; omega)).trans hrd_hp,
            by simpa [Nat.one_mul] using hrd_dp⟩
        · simp only [H0', ei, ↓reduceIte]
          have hhi := hH0_1 i hi1 (by omega)
          have hlt_n := hH0_lt i hi1 (by omega)
          exact ⟨(hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
              rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhi.1,
            (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
              rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hhi.2⟩,
      fun u hu hfz => by
        have hu_lt : u < n := by by_cases eu : u = n; subst eu; exact absurd hfz hnz; omega
        exact (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
          rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hzero_1 u hu_lt hfz),
      fun i hi => (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
        rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans (hfreq0_1 i hi),
      fun i hi => by
        obtain ⟨fc, dl, hfc, hdl⟩ := hfcdl_1 i hi
        exact ⟨fc, dl,
          (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hfc,
          (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hdl⟩,
      fun i hi => by
        by_cases ei : i = n
        · subst ei; exact ⟨0#8, by simpa [Nat.one_mul] using hrd_dp⟩
        · obtain ⟨dv, hdv⟩ := hdep_1 i hi
          exact ⟨dv, (hbm_1C.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits, Nat.one_mul]
            rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)).trans hdv⟩⟩
  · have hfz : freq0 n = 0 := Classical.not_not.mp hnz
    rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_ctData_write_eq (baseOff := tk.treeOff) (idx := n) (foff := 2) (v := 0#16)
      h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) htk_b.2.2.2.1 (by omega) (by omega)
      (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
    intro mC hbm_ln hrd_ln
    simp only [SymState.exitBlock,
      show ∀ a b c d e f g, (buildTreeRegs a b c d e f g).length = 9 from fun _ _ _ _ _ _ _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only
    have hrs_n0 : (buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef).set "n"
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int))) (.int .i32) =
      buildTreeRegs stBid tk stVal (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
        .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef := rfl
    rw [hrs_n0]
    have hmeas_C : (btLoop0Ann prog).meas {
        regs := buildTreeRegs stBid tk stVal
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          .undef (.int .i32 (BitVec.ofInt IntKind.i32.bits mc0)) .undef
        stack := [], mem := mC, os := os } =
        tk.elems - (n + 1) := by
      change (BitVec.ofInt IntKind.i32.bits tk.elems).toInt.toNat -
        (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = _
      rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]
    refine ⟨by rw [hmeas_C]; omega, stBid, sblkS0, tk, n + 1, K0, mc0, freq0, H0, stVal,
      rfl, rfl, rfl, by omega, hmeas_C, by omega, rfl, rfl, hsbS0, hsrwS0, hsszS0, hsbaS0, hfreq0_S0,
      by rcases hmc0_inv with hL | ⟨a, b, c, d, e⟩; exact Or.inl hL; exact Or.inr ⟨a, b, by omega, d, e⟩,
      fun i hi1 hi2 => by have := hH0_lt i hi1 hi2; omega,
      hH0_mono,
      fun u hu => by
        by_cases eu : u = n
        · subst eu; simp only [hfz, ne_eq, not_true_eq_false, iff_false]
          rintro ⟨i, hi1, hi2, hi_eq⟩; have := hH0_lt i hi1 hi2; omega
        · exact hH0_iff u (by omega),
      (hbm_1.trans hbm_ln).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact Or.inl ⟨by omega, by omega⟩),
      (hbm_ln.readVal_nat_unchanged (off := 5300) hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhl_1,
      (hbm_ln.readVal_nat_unchanged (off := 5304) hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhm_1,
      fun i hi1 hi2 => by
        have hhi := hH0_1 i hi1 hi2
        have hlt_n := hH0_lt i hi1 hi2
        exact ⟨(hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhi.1,
          (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhi.2⟩,
      fun u hu hf0 => by
        by_cases eu : u = n
        · subst eu; exact hrd_ln
        · exact (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hzero_1 u (by omega) hf0),
      fun i hi => (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hfreq0_1 i hi),
      fun i hi => by
        obtain ⟨fc, dl, hfc, hdl⟩ := hfcdl_1 i hi
        refine ⟨fc, if i = n then 0#16 else dl,
          (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hfc, ?_⟩
        by_cases ei : i = n
        · subst ei; simp only [↓reduceIte]; exact hrd_ln
        · simp only [ei, ↓reduceIte]
          exact (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdl,
      fun i hi => by
        obtain ⟨dv, hdv⟩ := hdep_1 i hi
        exact ⟨dv, (hbm_ln.readVal_nat_unchanged hsb1 (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hdv⟩⟩

noncomputable def buildTreeSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  let fpq := pqdownheapSpec h userExt
  let fgb := genBitlenSpec h userExt
  let fgc := genCodesSpec h userExt
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fpq.spec)
      fgb.spec)
    fgc.spec

theorem buildTree_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (buildTreeSpecEnv h userExt)
      treesTU_fn_build_tree (buildTreeAnn prog) (BuildTreePre prog) (BuildTreePost prog) := by
  let fpq := pqdownheapSpec h userExt
  let fgb := genBitlenSpec h userExt
  let fgc := genCodesSpec h userExt
  have hctr_gc : (buildTreeSpecEnv h userExt).toContracts "gen_codes" = some fgc.spec.toCallContract := by
    unfold buildTreeSpecEnv
    rw [SpecEnv.toContracts_apply, ← show fgc.spec.sym = "gen_codes" from fgc.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_gb : (buildTreeSpecEnv h userExt).toContracts "gen_bitlen" = some fgb.spec.toCallContract := by
    unfold buildTreeSpecEnv
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [fgc.sym_eq]; decide),
      ← show fgb.spec.sym = "gen_bitlen" from fgb.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_pq : (buildTreeSpecEnv h userExt).toContracts "pqdownheap" = some fpq.spec.toCallContract := by
    unfold buildTreeSpecEnv
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [fgc.sym_eq]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [fgb.sym_eq]; decide),
      ← show fpq.spec.sym = "pqdownheap" from fpq.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, sblk, tk, freq0, optLen0, staticLen0,
    rfl, hsb, hsrw, hssz, hsba, htd, hopt0, hstat0, hfreq0, hfcdl0, hdep0⟩
  have htk_b := tk.bounds
  have htd_copy := htd
  rcases htd_copy with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, htd_dyn, htd_sd,
    hsd_b, hsd_ro, hsd_sz, _, _, _, _, _, hsd_elems, _, _, hst_spec⟩
  obtain ⟨stVal, hsd_st, hst_por, hst_prop⟩ : ∃ stVal : Val,
      Sem.readVal prog.tags m sdBid 0 (.ptr ctDataConstTy) = some stVal ∧
      (stVal = .null ∨ ∃ b off, stVal = .ptr b off) ∧
      (match tk.hasStatic with
       | false => stVal = .null
       | true => ∃ stB stBlk, stVal = .ptr stB 0 ∧ m.blocks stB = some stBlk ∧ stBlk.perm = .ro ∧
           4 * tk.elems ≤ stBlk.size ∧
           ∀ i < tk.elems, Sem.readVal prog.tags m stB (Int64.ofNat (4 * i + 2)) (.int .u16) =
             some (.int .u16 (BitVec.ofNat 16 (tk.staticLenFn i)))) := by
    cases hhs : tk.hasStatic <;> cases stOpt
    · simp only [hhs] at hst_spec ⊢; exact ⟨.null, hst_spec, Or.inl rfl, rfl⟩
    · simp only [hhs] at hst_spec
    · simp only [hhs] at hst_spec
    · rename_i p
      simp only [hhs] at hst_spec ⊢; rcases p with ⟨stB, stBlk⟩; rcases hst_spec with ⟨h0, h1, h2, h3, h4⟩
      exact ⟨.ptr stB 0, h0, Or.inr ⟨stB, 0, rfl⟩, ⟨stB, stBlk, rfl, h1, h2, h3, h4⟩⟩
  change Sem.readVal prog.tags m sdBid 20 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) at hsd_elems
  dsimp only [buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    HAdd.hAdd, Add.add, Nat.add, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map,
    List.any, List.contains, List.elem, Bool.or]
  simp only [Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  -- 0. `ct_data *tree = desc->dyn_tree;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
    (show treeDescSchema.field? "dyn_tree" = some ⟨"dyn_tree", 0, .ptr ctDataCTy, 8, 8⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide) htd_dyn ?_
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.stripConst]
  refine ⟨by rw [sizeofTy_ptr]; decide, by rw [alignofTy_ptr]; decide, rfl, Or.inr ⟨_, _, rfl⟩, fun _ hr => ?_⟩; subst hr
  -- 1. `const ct_data *stree = desc->stat_desc->static_tree;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "static_tree" = some ⟨"static_tree", 0, .ptr ctDataConstTy, 8, 8⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_st ?_
  refine vcCast_mono_k (fun _ _ ⟨ht, hb⟩ => ⟨by rw [sizeofTy_ptr]; decide, by rw [alignofTy_ptr]; decide, rfl, ht, hb⟩)
    (vcCast_ptr_bind hst_por ?_)
  -- 2. `int elems = desc->stat_desc->elems;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  change Sem.readVal prog.tags m sdBid 20 (.int .i32) =
    some (.int .i32 (BitVec.ofInt IntKind.i32.bits tk.elems)) at hsd_elems
  refine vcExprR_statDesc_read h.prog_tags_eq hsd_b
    (show staticTreeDescSchema.field? "elems" = some ⟨"elems", 20, .int .i32, 4, 4⟩ from rfl)
    (fun _ _ hc => by cases hc) (by decide)
    (vcExprR_treeDesc_read h.prog_tags_eq (Or.inr rfl) rfl (by decide) hsb (by dsimp only; omega)
      (show treeDescSchema.field? "stat_desc" = some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ from rfl)
      (fun _ _ hc => by cases hc) (by decide) htd_sd ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩)
    hsd_elems ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [bv32_cast_bv (by omega) (by omega)]
  -- 3. `int n, m;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]; dsimp only [List.map]; rw [vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  -- 4. `int max_code = -1;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  unfold vcUnary vcIntUnOp
  refine ⟨by decide, vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩⟩; subst hr
  rw [show BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32.promote
      (BitVec.ofInt IntKind.i32.promote.bits (-valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
      BitVec.ofInt IntKind.i32.bits (-1) by decide]
  -- 5. `int node;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only [List.length]
  -- 6. `s->heap_len = 0, s->heap_max = HEAP_SIZE;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
  refine vcD_stField_write_i32 (v := (0 : Nat)) h.prog_tags_eq rfl hsb hsrw hssz hsba
    fd_heap_len rfl rfl (by decide) (by decide)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
  intro mH1 hbm_hl0 hhl_0
  dsimp only at hbm_hl0 hhl_0 ⊢
  obtain ⟨sblkH1, hsbH1, hmetaH1, _⟩ := hbm_hl0.blkRel sblk hsb
  refine vcD_stField_write_i32 (v := (573 : Nat)) h.prog_tags_eq rfl hsbH1
    (hmetaH1.permEq.symm.trans hsrw) (by rw [hmetaH1.sizeEq]; exact hssz)
    (by rw [hmetaH1.baseAddrEq]; exact hsba) fd_heap_max rfl rfl (by decide) (by decide)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk,
          vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      refine vcBin_i32_arith (a := 256) (b := 1) (res := 257) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
        (by decide) (by decide) (by decide) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := 257) (b := 29) (res := 286) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
        (by decide) (by decide) (by decide) ?_
      refine vcBin_i32_arith (a := 2) (b := 286) (res := 572) (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl rfl rfl rfl rfl
        (by decide) (by decide) (by decide) ?_
      rw [vcExprR_lit_mk]
      exact vcBin_i32_arith (a := 572) (b := 1) (res := 573) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
        (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
  intro mI hbm_hm0 hhm_0
  dsimp only at hbm_hm0 hhm_0 ⊢
  have hbm_0I := hbm_hl0.trans hbm_hm0
  obtain ⟨sblkI, hsbI, hmetaI, _⟩ := hbm_0I.blkRel sblk hsb
  have hsrwI : sblkI.perm = .rw := hmetaI.permEq.symm.trans hsrw
  have hsszI : 5968 ≤ sblkI.size := by rw [hmetaI.sizeEq]; exact hssz
  have hsbaI : sblkI.baseAddr.toNat % 8 = 0 := by rw [hmetaI.baseAddrEq]; exact hsba
  have hfreq0_I : ∀ i < tk.elems, freq0 i < 65536 ∧
      Sem.readVal prog.tags mI stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq0 i))) :=
    fun i hi => ⟨(hfreq0 i hi).1, (hbm_0I.readVal_nat_unchanged hsb (by omega) (by
      rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hfreq0 i hi).2⟩
  -- 7. Loop 0: `for (n = 0; n < elems; n++) { ... }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_forLoop_mk]
  dsimp only
  constructor
  · refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only
    exact ⟨stBid, sblkI, tk, 0, 0, -1, freq0, fun _ => 0, stVal,
      rfl, rfl, rfl, by omega,
      by change (BitVec.ofInt IntKind.i32.bits tk.elems).toInt.toNat -
           (BitVec.ofInt IntKind.i32.bits (0 : Nat)).toInt.toNat = _
         rw [bv32_toNat_ofInt (by omega)]; rfl,
      Nat.le_refl _, rfl, rfl, hsbI, hsrwI, hsszI, hsbaI, hfreq0_I,
      Or.inl ⟨rfl, rfl⟩, fun _ a b => by omega, fun _ _ a b c => by omega, fun _ hu => by omega,
      (BlkMut.refl mI stBid).mono (fun _ hc => False.elim hc),
      (hbm_hm0.readVal_nat_unchanged (off := 5300) hsbH1 (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hhl_0,
      hhm_0, fun _ a b => by omega, fun _ hu => by omega,
      fun i hi => (hfreq0_I i hi).2,
      fun i hi => by
        obtain ⟨fc, dl, hfc, hdl⟩ := hfcdl0 i hi
        exact ⟨fc, dl,
          (hbm_0I.readVal_nat_unchanged hsb (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hfc,
          (hbm_0I.readVal_nat_unchanged hsb (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdl⟩,
      fun i hi => by
        obtain ⟨dv, hdv⟩ := hdep0 i hi
        exact ⟨dv, (hbm_0I.readVal_nat_unchanged hsb (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans hdv⟩⟩
  · intro meas0 sL0 hinv0
    rcases hinv0 with ⟨stBid0, sblk0', tk0, n, K0, mc0, freq0', H0, stVal0,
      hstk0, _, hos0, hn_le, hmeas0, hK0_le, hr0_0, hr1_0,
      hsb0', hsrw0', hssz0', hsba0', hfr0', hmc0_inv, hH0_lt, hH0_mono, hH0_iff,
      hbm_L0, hhl_L0, hhm_L0, hH0_L0, hzero_L0, hfreq0_L0, hfcdl_L0, hdep_L0⟩
    have ⟨hst_eq, htk_eq, hsv_eq, _, _, _, _⟩ := buildTreeRegs_inj hr0_0.symm
    subst stBid0 tk0 stVal0
    rw [hsbI, Option.some.injEq] at hsb0'; subst sblk0'
    have hfr0_eq : ∀ i < tk.elems, freq0' i = freq0 i := by
      intro i hi
      have heq := (hfr0' i hi).2.symm.trans (hfreq0_I i hi).2
      injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (hfr0' i hi).1, Nat.mod_eq_of_lt (hfreq0_I i hi).1] at htn; exact htn
    rcases sL0 with ⟨rL0, stkL0, mL0, osL0⟩
    dsimp only at hstk0 hos0 hr1_0 hbm_L0 hhl_L0 hhm_L0 hH0_L0 hzero_L0 hfreq0_L0 hfcdl_L0 hdep_L0
    subst stkL0; subst osL0; subst rL0
    obtain ⟨sblkL0, hsbL0, hmetaL0, _⟩ := hbm_L0.blkRel sblkI hsbI
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := n) (b := tk.elems) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hn_lt : n < tk.elems
    · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hbody := buildTree_loop0_body_vc (contracts := (buildTreeSpecEnv h userExt).toContracts)
        (gEnv := gEnv) (os := os) (stVal := stVal)
        h hsbI hsrwI hsszI hsbaI hfr0' hn_lt hK0_le hmc0_inv hH0_lt hH0_mono hH0_iff
        hbm_L0 hhl_L0 hhm_L0 hH0_L0 hzero_L0 hfreq0_L0 hfcdl_L0 hdep_L0
      dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
        List.any, List.contains, List.elem, Bool.or, annStmtAt] at hbody
      rw [hmeas0]; exact hbody _ _ _
    · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hn_eq : n = tk.elems := by omega
      subst hn_eq
      have hbm0_L0 : BlkMut m mL0 stBid (BuildTreeModByte tk) :=
        (hbm_0I.trans hbm_L0).mono (fun _ hi => by
          rcases hi with (h1 | h2) | (h3 | h4)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inl h3
          · exact Or.inr (Or.inr (Or.inl h4)))
      have hl1 := buildTree_loop1_vc (os := os) (stVal := stVal) (r0Len := 2) (freq0 := freq0) (H0 := H0)
        h userExt fpq fgb fgc hctr_pq hctr_gb hctr_gc hsb hsrw hsbL0
        (hmetaL0.permEq.symm.trans hsrwI) (by rw [hmetaL0.sizeEq]; exact hsszI)
        (by rw [hmetaL0.baseAddrEq]; exact hsbaI)
        htd hst_por
        (by
          cases hhs : tk.hasStatic
          · rw [hhs] at hst_prop; exact hst_prop
          · rw [hhs] at hst_prop
            rcases hst_prop with ⟨stB, stBlk, rfl, hstb0, hst_ro, hst_sz, hst_rd⟩
            have hne_st : stB ≠ stBid := fun heq => by
              subst heq; rw [hsb, Option.some.injEq] at hstb0; subst hstb0; rw [hsrw] at hst_ro; cases hst_ro
            have hstbL0 := hbm0_L0.otherEq stB hne_st
            exact ⟨stB, stBlk, rfl, hstbL0.trans hstb0, hst_ro, hst_sz,
              fun i hi => (readVal_eq_of_blocks_eq prog.tags hstbL0 _ _).trans (hst_rd i hi)⟩)
        hopt0 hstat0 hfreq0 hK0_le
        (by
          rcases hmc0_inv with hL | ⟨h1, h2, h3, h4, h5⟩
          · exact Or.inl hL
          · exact Or.inr ⟨h1, h2, h3, fun h2K => by have := hH0_mono 1 K0 (Nat.le_refl _) (by omega) (Nat.le_refl _); omega,
              h5, K0, h1, Nat.le_refl _, h4⟩)
        (fun i i' hi1 hi2 hi1' hi2' heq => by
          rcases Nat.lt_trichotomy i i' with hlt | rfl | hgt
          · have := hH0_mono i i' hi1 hlt hi2'; omega
          · rfl
          · have := hH0_mono i' i hi1' hgt hi2; omega)
        (fun u hu => (hH0_iff u hu).trans ⟨fun hnz => hfr0_eq u hu ▸ hnz, fun hnz => (hfr0_eq u hu).symm ▸ hnz⟩)
        hbm0_L0 hhl_L0 hhm_L0 hH0_L0
        (fun u hu hfz => hzero_L0 u hu ((hfr0_eq u hu).trans hfz))
        (fun i hi => ⟨(hfreq0 i hi).1, hfr0_eq i hi ▸ hfreq0_L0 i hi⟩)
        hfcdl_L0 hdep_L0
        (((hbm_0I.trans hbm_L0).readVal_nat_unchanged (off := 5912) hsb (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
          rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)) <;> omega)).trans hopt0)
        (((hbm_0I.trans hbm_L0).readVal_nat_unchanged (off := 5920) hsb (by omega) (by
          rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]
          rintro j hj ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)) <;> omega)).trans hstat0)
      dsimp only [buildTreeStmts, buildTreeAnn, loopAt4, treesTU_fn_build_tree, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, HAdd.hAdd, Add.add, Nat.add,
        List.any, List.contains, List.elem, Bool.or, List.drop] at hl1
      exact hl1

/-! ## 3. `buildTreeSpec : FrozenCallSpec` -/

noncomputable def buildTreeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_build_tree (BuildTreePre prog) (BuildTreePost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (buildTreeSpecEnv h userExt)
    treesTU_fn_build_tree (buildTreeAnn prog) (BuildTreePre prog) (BuildTreePost prog)
    h.prog_fns_build_tree (buildTreeAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_build_tree] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (buildTree_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, sblk, _, _, _, _, rfl, hsb, _⟩
      ⟨_, rfl, stBid', _, _, _, _, _, _, _, harg, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with hsb_eq _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect ((hslot.agree stBid hnot).trans hsb),
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨rfl, rfl, stBid, tk, maxCode, hm, freq0, lenFinal, optLen0, staticLen0,
       harg, hopt0, hstat0, hfreq0, hbm, hmc1, hmc_lt, hhm2, hhm_lt,
       hmc_rd, hhl_rd, hhm_rd, hlen_rd, hhi_z, hpos_len, hcode_rd, hfcdl, hbl_rd, hdep_rd, hopt1, hstat1, hnopt, hnopt2, hkraft⟩
    have hag : m2.blocks stBid = m1.blocks stBid := hblks stBid
    exact ⟨rfl, rfl, stBid, tk, maxCode, hm, freq0, lenFinal, optLen0, staticLen0,
      harg, hopt0, hstat0, hfreq0,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      hmc1, hmc_lt, hhm2, hhm_lt,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hmc_rd,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hhl_rd,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hhm_rd,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hlen_rd i hi).2⟩,
      hhi_z, hpos_len,
      fun i hi hnz => let ⟨c, hc, hrd⟩ := hcode_rd i hi hnz; ⟨c, hc, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hrd⟩,
      fun i hi => let ⟨fc, dl, h1, h2⟩ := hfcdl i hi
        ⟨fc, dl, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h2⟩,
      fun b hb => let ⟨bv, h1⟩ := hbl_rd b hb; ⟨bv, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h1⟩,
      fun i hi => let ⟨dv, h1⟩ := hdep_rd i hi; ⟨dv, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h1⟩,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hopt1,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hstat1, hnopt, hnopt2, hkraft⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, sblk, tk, freq0, optLen0, staticLen0,
       rfl, hsb, hsrw, hssz, hsba, htd, hopt0, hstat0, hfreq0, hfcdl0, hdep0⟩
    have hs_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    rcases htd with ⟨sdBid, ebBid, sdblk, ebblk, stOpt, r0, r16, hsd_b, hsd_ro, hsd_sz,
      heb_b, heb_ro, heb_sz, r_eb, r_base, r_el, r_ml, heb_rd, hst_sp⟩
    have hsd_eq := hslot.agree sdBid (hslot.not_mem_of_some hsd_b)
    have heb_eq := hslot.agree ebBid (hslot.not_mem_of_some heb_b)
    refine ⟨stBid, sblk, tk, freq0, optLen0, staticLen0,
      rfl, hs_eq.trans hsb, hsrw, hssz, hsba,
      ⟨sdBid, ebBid, sdblk, ebblk, stOpt,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r0,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans r16,
        hsd_eq.trans hsd_b, hsd_ro, hsd_sz, heb_eq.trans heb_b, heb_ro, heb_sz,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_eb,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_base,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_el,
        (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans r_ml,
        fun j hj => (readVal_eq_of_blocks_eq prog.tags heb_eq _ _).trans (heb_rd j hj), ?_⟩,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hstat0,
      fun i hi => ⟨(hfreq0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hfreq0 i hi).2⟩,
      fun i hi => let ⟨fc, dl, h1, h2⟩ := hfcdl0 i hi
        ⟨fc, dl, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h2⟩,
      fun i hi => let ⟨dv, h1⟩ := hdep0 i hi; ⟨dv, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans h1⟩⟩
    cases hhs : tk.hasStatic <;> cases stOpt
    · simp only [hhs] at hst_sp ⊢; exact (readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans hst_sp
    · simp only [hhs] at hst_sp
    · simp only [hhs] at hst_sp
    · rename_i p
      simp only [hhs] at hst_sp ⊢; rcases p with ⟨stB, stBlk⟩
      rcases hst_sp with ⟨h0, h1, h2, h3, h4⟩
      have hst_eq := hslot.agree stB (hslot.not_mem_of_some h1)
      exact ⟨(readVal_eq_of_blocks_eq prog.tags hsd_eq _ _).trans h0, hst_eq.trans h1, h2, h3,
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (h4 i hi)⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, sblk, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, rfl, stBid', tk, maxCode, hm, freq0, lenFinal, optLen0, staticLen0,
       harg, hopt0, hstat0, hfreq0, hbm, hmc1, hmc_lt, hhm2, hhm_lt,
       hmc_rd, hhl_rd, hhm_rd, hlen_rd, hhi_z, hpos_len, hcode_rd, hfcdl, hbl_rd, hdep_rd, hopt1, hstat1, hnopt, hnopt2, hkraft⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hsb_eq _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hs_in := hslot.agree stBid hnot
    have hs_drop : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
      dropBlks_blocks_not_mem _ _ hnot
    exact ⟨rfl, rfl, stBid, tk, maxCode, hm, freq0, lenFinal, optLen0, staticLen0,
      harg,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hopt0,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hstat0,
      fun i hi => ⟨(hfreq0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hfreq0 i hi).2⟩,
      hbm.dropBlks_step hslot hnot, hmc1, hmc_lt, hhm2, hhm_lt,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hmc_rd,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hhl_rd,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hhm_rd,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hlen_rd i hi).2⟩,
      hhi_z, hpos_len,
      fun i hi hnz => let ⟨c, hc, hrd⟩ := hcode_rd i hi hnz; ⟨c, hc, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hrd⟩,
      fun i hi => let ⟨fc, dl, h1, h2⟩ := hfcdl i hi
        ⟨fc, dl, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h2⟩,
      fun b hb => let ⟨bv, h1⟩ := hbl_rd b hb; ⟨bv, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h1⟩,
      fun i hi => let ⟨dv, h1⟩ := hdep_rd i hi; ⟨dv, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h1⟩,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hopt1,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans hstat1, hnopt, hnopt2, hkraft⟩

end Zlib.Proof.TreesBuildTree
