import Zlib.Code.«inftrees.c»
import Zlib.Proof.Core.AutoHelpers
import Zlib.Proof.Math.Inftrees

/-!
# Shared Mathematical, Memory, and VCGen Infrastructure for `inftrees.c` (`Zlib.Proof.InftreesTable`)

Exports pure Huffman math bridges, `SlotValid` / `code` aggregate copy & field-write helpers,
`TableCtx` / `TableFrame` / `TableRegVals` state wrappers, loop invariants (`loop0Inv`–`loop10Inv`),
annotated body `inflateTableAnn`, and C99 arithmetic/pointer helpers shared by
`Zlib.Proof.InftreesStage2` and `Zlib.Proof.Inftrees`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

theorem localEffect_to_framePreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop} {allowed : BlockSet}
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False))
    (hallow : ∀ b, (TouchesBlock mr b ∨ mb b) → allowed b) :
    FramePreserved m m' allowed := by
  rcases heff with ⟨_, _, hpres, _, _, hall⟩
  refine ⟨fun b hs hna => hpres b hs (fun ht => hna (hallow b (Or.inl ht)))
      (fun hm => hna (hallow b (Or.inr hm))) id,
    fun b blk hn hs _ => ?_⟩
  obtain ⟨_, _, hkind⟩ := hall b blk hn hs
  rcases hkind with hro | ⟨hf, _⟩
  · exact hro
  · exact False.elim hf

theorem localEffect_preserves_libGlobalsOk {prog : Prog} {gEnv : Env}
    {m0 : Mem} {os0 : OSState} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False))
    (hrw : ∀ b, (TouchesBlock mr b ∨ mb b) → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  rcases heff with ⟨_, hos, hpres, hmut, _, _⟩
  subst hos
  obtain ⟨eblk, heblk, hsz, hal, hperm, hkind⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0 hne
    have hmeq : m.blocks b = m0.blocks b := hbase.roGlobals b hm0 hne
    have hms : (m.blocks b).isSome = true := by rw [hmeq]; exact hm0
    have hnot : ¬ (TouchesBlock mr b ∨ mb b) := by
      intro htm
      obtain ⟨blk, hb, hrwb⟩ := hrw b htm
      rcases Option.isSome_iff_exists.mp hm0 with ⟨m0blk, hm0b⟩
      have hro := hnon.1 b m0blk hm0b hne
      rw [hmeq, hm0b] at hb
      cases hb
      rw [hrwb] at hro
      cases hro.1
    have hnot' := not_or.mp hnot
    rw [hpres b hms hnot'.1 hnot'.2 id, hmeq]
  · by_cases htm : TouchesBlock mr os'.errnoBlk ∨ mb os'.errnoBlk
    · obtain ⟨eblk', heblk', hmeta, _⟩ := hmut os'.errnoBlk eblk heblk htm id
      exact ⟨eblk', heblk', hmeta.1.trans hsz, hmeta.2.1.trans hal,
        hmeta.2.2.1.trans hperm, hmeta.2.2.2.1.trans hkind⟩
    · have hnot' := not_or.mp htm
      rw [hpres os'.errnoBlk (by simp [heblk]) hnot'.1 hnot'.2 id]
      exact ⟨eblk, heblk, hsz, hal, hperm, hkind⟩


/-! ## Section 2 — Pure Mathematical Bridges for `inflate_table` -/

section MathBridges

theorem codeSlotEntryValid_mono_count {isRoot isDist : Bool} {c1 c2 root op bits val : Nat}
    (hle : c1 ≤ c2) (h : CodeSlotEntryValid isRoot isDist c1 root op bits val) :
    CodeSlotEntryValid isRoot isDist c2 root op bits val := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_cases h16 : op &&& 16 ≠ 0
  · simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte] at h4 ⊢; exact h4
  · simp only [h16, ne_eq, ↓reduceIte] at h4 ⊢
    by_cases hsub : op &&& 64 = 0 ∧ op ≠ 0
    · simp only [hsub] at h4 ⊢
      rcases h4 with ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, a5, Nat.le_trans a6 hle⟩
    · simp only [hsub, ↓reduceIte] at h4 ⊢; exact h4

theorem lbase_lext_entry_valid :
    ∀ i : Fin 29,
      let op := (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableLextVals[i.val]!).toNat).toNat
      let val := (BitVec.ofInt 16 inflateTableLbaseVals[i.val]!).toNat
      op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 5 ∧ op &&& 64 = 0 ∧
      3 ≤ val ∧ val + ((1 <<< (op &&& 15)) - 1) ≤ 258 := by
  decide

theorem dbase_dext_entry_valid :
    ∀ i : Fin 32,
      let op := (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableDextVals[i.val]!).toNat).toNat
      let val := (BitVec.ofInt 16 inflateTableDbaseVals[i.val]!).toNat
      (op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 13 ∧ op &&& 64 = 0 ∧
        1 ≤ val ∧ val + ((1 <<< (op &&& 15)) - 1) ≤ 32768) ∨
      (op &&& 16 = 0 ∧ op &&& 64 ≠ 0) := by
  decide

theorem Tc_zero_of_all_cnt_zero {f : Nat → Nat} {n : Nat} :
    ∀ l, (∀ j, 1 ≤ j → j ≤ l → cnt f n j = 0) → Tc f n l = 0
  | 0, _ => rfl
  | l + 1, h => by
    show Tc f n l + cnt f n (l + 1) = 0
    rw [Tc_zero_of_all_cnt_zero l (fun j h1 h2 => h j h1 (by omega)), h (l + 1) (by omega) (Nat.le_refl _)]

theorem Tc_eq_of_cnt_zero_above {f : Nat → Nat} {n : Nat} {a b : Nat} (hab : a ≤ b)
    (hz : ∀ l, a < l → l ≤ b → cnt f n l = 0) :
    Tc f n b = Tc f n a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e]
    show Tc f n (a + d) + cnt f n (a + d + 1) = Tc f n a
    rw [ih (by omega) (fun l h1 h2 => hz l h1 (by omega)), hz (a + d + 1) (by omega) (by omega), Nat.add_zero]

theorem mxl_eq_of_count {f : Nat → Nat} {n mx : Nat}
    (h1 : 1 ≤ mx) (h2 : mx ≤ MAXBITS) (hpos : 0 < cnt f n mx)
    (hz : ∀ l, mx < l → l ≤ MAXBITS → cnt f n l = 0) :
    0 < Tc f n MAXBITS ∧ Tc f n mx = Tc f n MAXBITS ∧ mxl f n = mx := by
  have hTeq : Tc f n MAXBITS = Tc f n mx := Tc_eq_of_cnt_zero_above h2 hz
  have hTsucc := Tc_succ' (f := f) (n := n) h1
  have hTpos : 0 < Tc f n MAXBITS := by omega
  have hlast : Tc f n MAXBITS - 1 < Tc f n MAXBITS := by omega
  have hmxl : mxl f n = mx := by
    unfold mxl
    exact (lenAt_eq_iff (f := f) (n := n) h1 h2 hlast).mpr ⟨by omega, by omega⟩
  exact ⟨hTpos, hTeq.symm, hmxl⟩

theorem mnl_eq_of_count {f : Nat → Nat} {n mn : Nat}
    (h1 : 1 ≤ mn) (h2 : mn ≤ MAXBITS) (hpos : 0 < cnt f n mn)
    (hz : ∀ l, 1 ≤ l → l < mn → cnt f n l = 0) :
    0 < Tc f n MAXBITS ∧ Tc f n (mn - 1) = 0 ∧ mnl f n = mn := by
  have hTz : Tc f n (mn - 1) = 0 := Tc_zero_of_all_cnt_zero (mn - 1) (fun j h1' h2' => hz j h1' (by omega))
  have hTsucc := Tc_succ' (f := f) (n := n) h1
  have hTmn : 0 < Tc f n mn := by omega
  have hTpos : 0 < Tc f n MAXBITS := Nat.lt_of_lt_of_le hTmn (Tc_mono h2)
  have hmnl : mnl f n = mn := by
    unfold mnl
    exact (lenAt_eq_iff (f := f) (n := n) h1 h2 hTpos).mpr ⟨by omega, by omega⟩
  exact ⟨hTpos, hTz, hmnl⟩

theorem cnt_zero_of_all_le {f : Nat → Nat} {n B l : Nat}
    (hbound : ∀ i < n, f i ≤ B) (hl : B < l) : cnt f n l = 0 := by
  unfold cnt fl
  suffices h : (List.range n).filter (fun s => f s == l) = [] by rw [h]; rfl
  rw [List.filter_eq_nil_iff]
  intro s hs
  have hlt := List.mem_range.mp hs
  have hle := hbound s hlt
  simp only [beq_iff_eq]; omega

theorem single_code_of_incomplete {f : Nat → Nat} {n : Nat}
    (hfit : Fits f n) (hnot : ¬ Complete f n)
    (hpos : 0 < Tc f n MAXBITS) (hmx : mxl f n = 1) :
    Tc f n MAXBITS = 1 ∧ cnt f n 1 = 1 ∧ mnl f n = 1 ∧ lenAt f n 0 = 1 ∧ val f n 0 = 0 := by
  have hmnB := mnl_bounds (f := f) (n := n) hpos
  have hmn_le : mnl f n ≤ mxl f n := mnl_le_lenAt (show Tc f n MAXBITS - 1 < Tc f n MAXBITS by omega)
  have hmn1 : mnl f n = 1 := by omega
  have hlast_le : Tc f n MAXBITS - 1 < Tc f n 1 :=
    (lenAt_le_iff (f := f) (n := n) (l := 1) (by unfold MAXBITS; omega) (by omega)).mp (by change mxl f n ≤ 1; omega)
  have hTc_le : Tc f n 1 ≤ Tc f n MAXBITS := Tc_mono (by unfold MAXBITS; omega)
  have hTc1 : Tc f n 1 = Tc f n MAXBITS := by omega
  have hgap := Kc_gap (f := f) (n := n) 1 (MAXBITS - 1) (by rw [show 1 + (MAXBITS - 1) = MAXBITS by unfold MAXBITS; omega]; exact hTc1.symm)
  rw [show 1 + (MAXBITS - 1) = MAXBITS by unfold MAXBITS; omega] at hgap
  have hK1 : Kc f n 1 = cnt f n 1 := by simp [Kc]
  have hT1 : Tc f n 1 = cnt f n 1 := by simp [Tc]
  have hKmax : Kc f n MAXBITS ≤ 2 ^ MAXBITS := hfit MAXBITS (by unfold MAXBITS; omega) (Nat.le_refl _)
  have hKne : Kc f n MAXBITS ≠ 2 ^ MAXBITS := hnot
  rw [hgap, hK1] at hKmax hKne
  have hpow : 2 ^ MAXBITS = 2 ^ (MAXBITS - 1) * 2 := by unfold MAXBITS; decide
  have hpow_pos : 0 < 2 ^ (MAXBITS - 1) := Nat.two_pow_pos _
  have hcnt1 : cnt f n 1 = 1 := by
    rw [hpow] at hKmax hKne
    have hlt2 : cnt f n 1 < 2 := by
      apply Classical.byContradiction; intro hge
      have : 2 ^ (MAXBITS - 1) * 2 ≤ 2 ^ (MAXBITS - 1) * cnt f n 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  exact ⟨by omega, hcnt1, hmn1, hmn1, val_zero hpos⟩

theorem mnl_le_four_of_complete_codes {f : Nat → Nat} {n : Nat}
    (hcomp : Complete f n) (hpos : 0 < Tc f n MAXBITS) (hn : n ≤ 19) : mnl f n ≤ 4 := by
  obtain ⟨hpow, htle⟩ := pow_mnl_le_of_complete hcomp hpos
  apply Classical.byContradiction
  intro hge
  have : 2 ^ 5 ≤ 2 ^ mnl f n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem clampRoot_le_root0_of_type {f : Nat → Nat} {n tc root0 : Nat}
    (htc : tc ≤ 2)
    (hn0 : tc = 0 → n ≤ 19) (hn1 : tc = 1 → n ≤ 286) (hn2 : tc = 2 → n ≤ 32)
    (hr0 : tc = 0 → 4 ≤ root0) (hr1 : tc = 1 → 8 ≤ root0) (hr2 : tc = 2 → 5 ≤ root0)
    (h1r : 1 ≤ root0) (hpos : 0 < Tc f n MAXBITS)
    (hcase : Complete f n ∨ (tc ≠ 0 ∧ mxl f n = 1)) :
    clampRoot root0 (mnl f n) (mxl f n) ≤ root0 := by
  apply clampRoot_le_of_min (Nat.le_refl root0)
  rcases hcase with hcomp | ⟨_, hmx1⟩
  · rcases (by omega : tc = 0 ∨ tc = 1 ∨ tc = 2) with rfl | rfl | rfl
    · exact Nat.le_trans (mnl_le_four_of_complete_codes hcomp hpos (hn0 rfl)) (hr0 rfl)
    · exact Nat.le_trans (mnl_le_eight_of_complete_lens hcomp hpos (by have := hn1 rfl; omega)) (hr1 rfl)
    · exact Nat.le_trans (mnl_le_five_of_complete_dists hcomp hpos (hn2 rfl)) (hr2 rfl)
  · have hmn_le : mnl f n ≤ mxl f n := mnl_le_lenAt (show Tc f n MAXBITS - 1 < Tc f n MAXBITS by omega)
    omega

theorem wsAux_getElem_eq_fl {f : Nat → Nat} {n : Nat} :
    ∀ L l j (h1 : 1 ≤ l) (h2 : l ≤ L) (hj : j < cnt f n l),
      (wsAux f n L)[Tc f n (l - 1) + j]'(by
        rw [wsAux_length]
        have ha := Tc_succ' (f := f) (n := n) h1
        have hb := Tc_mono (f := f) (n := n) h2
        omega) = (fl f l n)[j]'hj
  | 0, _, _, h1, h2, _ => by omega
  | L + 1, l, j, h1, h2, hj => by
    by_cases hlt : l ≤ L
    · have hlen := wsAux_length (f := f) (n := n) L
      have hts := Tc_succ' (f := f) (n := n) h1
      have htm := Tc_mono (f := f) (n := n) hlt
      have hidx : Tc f n (l - 1) + j < (wsAux f n L).length := by omega
      simp only [wsAux, List.getElem_append_left hidx]
      exact wsAux_getElem_eq_fl L l j h1 hlt hj
    · have heq : l = L + 1 := by omega
      subst heq
      have hlen := wsAux_length (f := f) (n := n) L
      have hge : (wsAux f n L).length ≤ Tc f n L + j := by omega
      simp only [wsAux, Nat.add_sub_cancel, List.getElem_append_right hge, hlen, Nat.add_sub_cancel_left]
      rfl

theorem work_eq_wsAux_of_buckets {f : Nat → Nat} {n : Nat} {w : Nat → Nat}
    (hb : ∀ l, 1 ≤ l → l ≤ MAXBITS → ∀ j (hj : j < cnt f n l),
      w (Tc f n (l - 1) + j) = (fl f l n)[j]'hj) :
    ∀ i < Tc f n MAXBITS,
      w i = (wsAux f n MAXBITS).getD i 0 ∧ w i < n ∧ f (w i) = lenAt f n i := by
  intro i hi
  obtain ⟨hl1, hl2⟩ := lenAt_bounds (f := f) (n := n) hi
  have hblk := (lenAt_eq_iff (f := f) (n := n) hl1 hl2 hi).mp rfl
  have hts := Tc_succ' (f := f) (n := n) hl1
  let l := lenAt f n i
  let j := i - Tc f n (l - 1)
  have hj : j < cnt f n l := by dsimp only [l, j]; omega
  have hi_eq : Tc f n (l - 1) + j = i := by dsimp only [l, j]; omega
  have hlen := wsAux_length (f := f) (n := n) MAXBITS
  have hws := wsAux_getElem_eq_fl (f := f) (n := n) MAXBITS l j hl1 hl2 hj
  have hwi : w i = (fl f l n)[j]'hj := by rw [← hi_eq]; exact hb l hl1 hl2 j hj
  have hgetD : (wsAux f n MAXBITS).getD i 0 = (wsAux f n MAXBITS)[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hweq : w i = (wsAux f n MAXBITS).getD i 0 := by
    rw [hgetD, hwi, ← hws]
    congr 1
  have hmem : (fl f l n)[j]'hj ∈ fl f l n := List.getElem_mem hj
  obtain ⟨hwn, hfw⟩ := mem_fl.mp hmem
  exact ⟨hweq, hwi ▸ hwn, hwi ▸ hfw⟩

/-- Canonical scaled Kraft cursor `K_sym ∈ [0, 2^15]`. -/
def canK (f : Nat → Nat) (n i : Nat) : Nat :=
  if i < Tc f n MAXBITS then val f n i * 2 ^ (MAXBITS - lenAt f n i) else 2 ^ MAXBITS

theorem canK_zero {f : Nat → Nat} {n : Nat} (hpos : 0 < Tc f n MAXBITS) :
    canK f n 0 = 0 := by
  unfold canK
  simp [hpos, val_zero hpos]

theorem canK_lt_eq {f : Nat → Nat} {n i : Nat} (hi : i < Tc f n MAXBITS) :
    canK f n i = val f n i * 2 ^ (MAXBITS - lenAt f n i) := by
  unfold canK; simp [hi]

theorem canK_end {f : Nat → Nat} {n : Nat} :
    canK f n (Tc f n MAXBITS) = 2 ^ MAXBITS := by
  unfold canK; simp

theorem canK_succ {f : Nat → Nat} {n i : Nat}
    (hcomp : Complete f n) (hi : i < Tc f n MAXBITS) :
    canK f n (i + 1) = canK f n i + 2 ^ (MAXBITS - lenAt f n i) := by
  rw [canK_lt_eq hi]
  by_cases hi1 : i + 1 < Tc f n MAXBITS
  · rw [canK_lt_eq hi1, val_succ hi1]
    have hmono := lenAt_mono (f := f) (n := n) (show i ≤ i + 1 by omega) hi1
    have hb := lenAt_bounds (f := f) (n := n) hi1
    rw [Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n (i + 1) - lenAt f n i + (MAXBITS - lenAt f n (i + 1)) = MAXBITS - lenAt f n i by omega,
      Nat.add_mul, Nat.one_mul]
  · have hT : Tc f n MAXBITS = i + 1 := by omega
    rw [← hT, canK_end]
    have hlast := val_last_of_Complete hcomp hT
    have hb := lenAt_bounds (f := f) (n := n) hi
    have hpow : 2 ^ MAXBITS = 2 ^ lenAt f n i * 2 ^ (MAXBITS - lenAt f n i) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← hlast, Nat.add_mul, Nat.one_mul]

theorem canK_div_root {f : Nat → Nat} {n R i : Nat}
    (hi : i < Tc f n MAXBITS) (hR : R ≤ lenAt f n i) :
    canK f n i / 2 ^ (MAXBITS - R) = pre f n R i := by
  rw [canK_lt_eq hi]
  have hb := lenAt_bounds (f := f) (n := n) hi
  have hpow : 2 ^ (MAXBITS - R) = 2 ^ (lenAt f n i - R) * 2 ^ (MAXBITS - lenAt f n i) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rfl

theorem pre_le_succ {f : Nat → Nat} {n R i : Nat}
    (hi : i + 1 < Tc f n MAXBITS) (hR : R ≤ lenAt f n i) :
    pre f n R i ≤ pre f n R (i + 1) := by
  have hi0 : i < Tc f n MAXBITS := by omega
  have hmono := lenAt_mono (f := f) (n := n) (show i ≤ i + 1 by omega) hi
  have hR1 : R ≤ lenAt f n (i + 1) := by omega
  have hb1 := lenAt_bounds (f := f) (n := n) hi
  have hK1 : canK f n i ≤ canK f n (i + 1) := by
    rw [canK_lt_eq hi0, canK_lt_eq hi, val_succ hi, Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n (i + 1) - lenAt f n i + (MAXBITS - lenAt f n (i + 1)) = MAXBITS - lenAt f n i by omega,
      Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_right _ _
  rw [← canK_div_root hi0 hR, ← canK_div_root hi hR1]
  exact Nat.div_le_div_right hK1

theorem subtable_start_next_same_group {f : Nat → Nat} {n R j0 : Nat}
    (hcomp : Complete f n) (hj0 : j0 < Tc f n MAXBITS)
    (hR : R < lenAt f n j0) (halign : val f n j0 % 2 ^ (lenAt f n j0 - R) = 0) :
    j0 + 1 < Tc f n MAXBITS ∧ pre f n R (j0 + 1) = pre f n R j0 := by
  obtain ⟨b1, _⟩ := lenAt_bounds (f := f) (n := n) hj0
  have hdvd2 : 2 ∣ 2 ^ (lenAt f n j0 - R) := by
    obtain ⟨k, hk⟩ : ∃ k, lenAt f n j0 - R = k + 1 := ⟨lenAt f n j0 - R - 1, by omega⟩
    rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have heven : val f n j0 % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd (val f n j0) hdvd2, halign]
  have hlt : j0 + 1 < Tc f n MAXBITS := by
    apply Classical.byContradiction; intro hge
    have hT : Tc f n MAXBITS = j0 + 1 := by omega
    have hlast := val_last_of_Complete hcomp hT
    have hpow2 : 2 ∣ 2 ^ lenAt f n j0 := by
      obtain ⟨k, hk⟩ : ∃ k, lenAt f n j0 = k + 1 := ⟨lenAt f n j0 - 1, by omega⟩
      rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := hpow2
    omega
  refine ⟨hlt, ?_⟩
  have hmono := lenAt_mono (f := f) (n := n) (show j0 ≤ j0 + 1 by omega) hlt
  have hsucc := val_succ (f := f) (n := n) hlt
  have hdm := Nat.div_add_mod (val f n j0) (2 ^ (lenAt f n j0 - R))
  rw [halign, Nat.add_zero] at hdm
  let p := val f n j0 / 2 ^ (lenAt f n j0 - R)
  have hpow : 2 ^ (lenAt f n j0 - R) * 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) =
      2 ^ (lenAt f n (j0 + 1) - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hval1 : val f n (j0 + 1) =
      2 ^ (lenAt f n (j0 + 1) - R) * p + 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) := by
    rw [hsucc, ← hdm, Nat.add_mul, Nat.one_mul]
    have h1 : 2 ^ (lenAt f n j0 - R) * p * 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) =
        2 ^ (lenAt f n (j0 + 1) - R) * p := by
      rw [Nat.mul_right_comm, hpow]
    rw [h1]
  have hpow_lt : 2 ^ (lenAt f n (j0 + 1) - lenAt f n j0) < 2 ^ (lenAt f n (j0 + 1) - R) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  unfold pre
  rw [hval1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hpow_lt, Nat.add_zero]

theorem codes_used_le_128 {R sub : Nat} (hR4 : 4 ≤ R) (hR6 : R ≤ 6) (hsub : sub ≤ 9) :
    2 ^ R + sub * 2 ^ (7 - R) ≤ 128 := by
  have : R = 4 ∨ R = 5 ∨ R = 6 := by omega
  rcases this with rfl | rfl | rfl <;> omega

theorem root_slot_covered_by_loop8 {f : Nat → Nat} {n R i sym : Nat}
    (hcomp : Complete f n) (hsym : sym < Tc f n MAXBITS)
    (hlen : lenAt f n sym ≤ R) (hR15 : R ≤ MAXBITS) (hi : i < 2 ^ R)
    (hlo : canK f n sym ≤ rev R i * 2 ^ (MAXBITS - R))
    (hhi : rev R i * 2 ^ (MAXBITS - R) < canK f n (sym + 1)) :
    ∃ m < 2 ^ (R - lenAt f n sym),
      i = rev (lenAt f n sym) (val f n sym) + m * 2 ^ lenAt f n sym := by
  rw [canK_succ hcomp hsym, canK_lt_eq hsym] at hhi
  rw [canK_lt_eq hsym] at hlo
  have hb := lenAt_bounds (f := f) (n := n) hsym
  let l := lenAt f n sym
  have hpow1 : 2 ^ (MAXBITS - l) = 2 ^ (R - l) * 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (MAXBITS - R)
  rw [hpow1, ← Nat.mul_assoc] at hlo hhi
  have hlo' : val f n sym * 2 ^ (R - l) ≤ rev R i := Nat.le_of_mul_le_mul_right hlo hpos
  have hhi' : rev R i < (val f n sym + 1) * 2 ^ (R - l) := by
    have : rev R i * 2 ^ (MAXBITS - R) < (val f n sym + 1) * 2 ^ (R - l) * 2 ^ (MAXBITS - R) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact hhi
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv : rev R i / 2 ^ (R - l) = val f n sym := by
    have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (R - l))).mpr hlo'
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (R - l))).mpr hhi'
    omega
  have hmod : i % 2 ^ l = rev l (val f n sym) := by
    have hrm := rev_mod_pow (R - l) l (rev R i)
    rw [show l + (R - l) = R by omega, rev_rev R i, Nat.mod_eq_of_lt hi, hdiv] at hrm
    exact hrm
  refine ⟨i / 2 ^ l, ?_, ?_⟩
  · have hpowR : 2 ^ R = 2 ^ (R - l) * 2 ^ l := by rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).mpr (hpowR ▸ hi)
  · have hdm := Nat.mod_add_div i (2 ^ l)
    rw [hmod, Nat.mul_comm] at hdm
    exact hdm.symm

theorem sub_slot_covered_by_loop8 {f : Nat → Nat} {n R curr offset sym : Nat}
    (hcomp : Complete f n) (hsym : sym < Tc f n MAXBITS)
    (hgt : R < lenAt f n sym) (hle : lenAt f n sym ≤ R + curr) (hRc : R + curr ≤ MAXBITS)
    (hoff : offset < 2 ^ curr)
    (hlo : canK f n sym ≤ (pre f n R sym * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)))
    (hhi : (pre f n R sym * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n (sym + 1)) :
    ∃ m < 2 ^ (curr - (lenAt f n sym - R)),
      offset = rev (lenAt f n sym) (val f n sym) / 2 ^ R + m * 2 ^ (lenAt f n sym - R) := by
  rw [canK_succ hcomp hsym, canK_lt_eq hsym] at hhi
  rw [canK_lt_eq hsym] at hlo
  let l := lenAt f n sym
  let d := l - R
  let p := pre f n R sym
  have hpow1 : 2 ^ (MAXBITS - l) = 2 ^ (curr - d) * 2 ^ (MAXBITS - (R + curr)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (MAXBITS - (R + curr))
  rw [hpow1, ← Nat.mul_assoc] at hlo hhi
  have hlo' : val f n sym * 2 ^ (curr - d) ≤ p * 2 ^ curr + rev curr offset :=
    Nat.le_of_mul_le_mul_right hlo hpos
  have hhi' : p * 2 ^ curr + rev curr offset < (val f n sym + 1) * 2 ^ (curr - d) := by
    have : (p * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) <
        (val f n sym + 1) * 2 ^ (curr - d) * 2 ^ (MAXBITS - (R + curr)) := by
      rw [Nat.add_mul (val f n sym) 1 (2 ^ (curr - d)), Nat.one_mul,
        Nat.add_mul (val f n sym * 2 ^ (curr - d)) (2 ^ (curr - d))]
      exact hhi
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv : (p * 2 ^ curr + rev curr offset) / 2 ^ (curr - d) = val f n sym := by
    have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (curr - d))).mpr hlo'
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (curr - d))).mpr hhi'
    omega
  have hpow_c : 2 ^ curr = 2 ^ d * 2 ^ (curr - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv2 : p * 2 ^ d + rev curr offset / 2 ^ (curr - d) = val f n sym := by
    rw [hpow_c, ← Nat.mul_assoc, Nat.mul_comm (p * 2 ^ d) (2 ^ (curr - d)),
      Nat.mul_add_div (Nat.two_pow_pos (curr - d))] at hdiv
    exact hdiv
  have hrem_lt : rev curr offset / 2 ^ (curr - d) < 2 ^ d := by
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (curr - d))).mpr (hpow_c ▸ rev_lt curr offset)
  have hv_mod : val f n sym % 2 ^ d = rev curr offset / 2 ^ (curr - d) := by
    rw [← hdiv2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hdiv_rev : rev l (val f n sym) / 2 ^ R = offset % 2 ^ d := by
    have hrd := rev_div_pow d R (val f n sym)
    rw [show R + d = l by omega] at hrd
    rw [hrd, hv_mod]
    have hrm := rev_mod_pow (curr - d) d (rev curr offset)
    rw [show d + (curr - d) = curr by omega, rev_rev curr offset, Nat.mod_eq_of_lt hoff] at hrm
    exact hrm.symm
  refine ⟨offset / 2 ^ d, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by rw [Nat.mul_comm]; exact hpow_c ▸ hoff)
  · have hdm := Nat.mod_add_div offset (2 ^ d)
    rw [← hdiv_rev, Nat.mul_comm] at hdm
    exact hdm.symm

theorem prev_subtable_complete_on_switch {f : Nat → Nat} {n R curr pPrev j : Nat}
    (hj : j < Tc f n MAXBITS) (hR : R ≤ lenAt f n j) (hRc : R + curr ≤ MAXBITS)
    (hlt : pPrev < pre f n R j) :
    ∀ offset < 2 ^ curr,
      (pPrev * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n j := by
  intro offset _
  have hrev := rev_lt curr offset
  have h1 : pPrev * 2 ^ curr + rev curr offset < (pPrev + 1) * 2 ^ curr := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (pPrev + 1) * 2 ^ curr ≤ pre f n R j * 2 ^ curr :=
    Nat.mul_le_mul_right _ hlt
  have h3 : (pPrev * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) <
      pre f n R j * 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h2) (Nat.two_pow_pos _)
  have hpow : 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) = 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.mul_assoc, hpow] at h3
  have hdiv := canK_div_root (f := f) (n := n) (R := R) hj hR
  have hmul : pre f n R j * 2 ^ (MAXBITS - R) ≤ canK f n j := by
    rw [← hdiv, Nat.mul_comm]; exact Nat.mul_div_le _ _
  omega

theorem new_subtable_empty_on_switch {f : Nat → Nat} {n R curr j0 : Nat}
    (hj0 : j0 < Tc f n MAXBITS) (hR : R < lenAt f n j0) (hRc : R + curr ≤ MAXBITS)
    (halign : val f n j0 % 2 ^ (lenAt f n j0 - R) = 0) :
    ∀ offset < 2 ^ curr,
      ¬ ((pre f n R j0 * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) < canK f n j0) := by
  intro offset _
  have hdm := Nat.div_add_mod (val f n j0) (2 ^ (lenAt f n j0 - R))
  rw [halign, Nat.add_zero] at hdm
  have hb := lenAt_bounds (f := f) (n := n) hj0
  have hK : canK f n j0 = pre f n R j0 * 2 ^ (MAXBITS - R) := by
    rw [canK_lt_eq hj0, ← hdm]
    unfold pre
    rw [Nat.mul_comm (2 ^ (lenAt f n j0 - R)) _, Nat.mul_assoc, ← Nat.pow_add,
      show lenAt f n j0 - R + (MAXBITS - lenAt f n j0) = MAXBITS - R by omega]
  have hpow : 2 ^ curr * 2 ^ (MAXBITS - (R + curr)) = 2 ^ (MAXBITS - R) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge : pre f n R j0 * 2 ^ (MAXBITS - R) ≤
      (pre f n R j0 * 2 ^ curr + rev curr offset) * 2 ^ (MAXBITS - (R + curr)) := by
    rw [Nat.add_mul, Nat.mul_assoc, hpow]; omega
  rw [hK]; omega

theorem testBit_iff_and_two_pow_ne_zero (h e : Nat) :
    h.testBit e = true ↔ h &&& 2 ^ e ≠ 0 := by
  constructor
  · intro ht hz
    have h1 := congrArg (fun x => x.testBit e) hz
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, ht, Bool.and_true, Nat.zero_testBit] at h1
    cases h1
  · intro hne
    by_cases ht : h.testBit e = true
    · exact ht
    · exfalso; apply hne
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hk : e = k
      · subst hk; simp [ht]
      · simp [hk]

end MathBridges

/-! ## Section 3 — Memory, `LocalEffect`, `ArraySlice`, and `code` Copy Helpers -/

section MemHelpers

/-- Valid slot predicate for slot `idx` of a Huffman decoding table rooted at `(tb, toff)`. -/
def SlotValid (tags : TypeEnv) (m : Mem) (tb : BlockId) (toff : Int64)
    (root used : Nat) (isDist : Bool) (idx : Nat) : Prop :=
  ∃ op bits val : Nat,
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 op)) ∧
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 bits)) ∧
    Sem.readVal tags m tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 val)) ∧
    op < 256 ∧ bits < 256 ∧ val < 65536 ∧
    CodeSlotEntryValid (decide (idx < 2 ^ root)) isDist used root op bits val

theorem SlotValid.mono_used {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {root u1 u2 : Nat} {isDist : Bool} {idx : Nat}
    (hle : u1 ≤ u2) (h : SlotValid tags m tb toff root u1 isDist idx) :
    SlotValid tags m tb toff root u2 isDist idx := by
  rcases h with ⟨op, bits, val, h1, h2, h3, h4, h5, h6, hv⟩
  exact ⟨op, bits, val, h1, h2, h3, h4, h5, h6, codeSlotEntryValid_mono_count hle hv⟩

theorem SlotValid.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {tb : BlockId} {toff : Int64}
    {root used : Nat} {isDist : Bool} {idx : Nat}
    (heq : m2.blocks tb = m1.blocks tb) (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  rcases h with ⟨op, bits, val, h1, h2, h3, h4, h5, h6, hv⟩
  refine ⟨op, bits, val, ?_, ?_, ?_, h4, h5, h6, hv⟩
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h1
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h2
  · rw [readVal_eq_of_blocks_eq tags heq]; exact h3

theorem SlotValid.of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem} {tb b2 : BlockId} {toff : Int64}
    {lo hi root used : Nat} {isDist : Bool} {idx : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : tb ≠ b2)
    (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx :=
  h.of_blocks_eq (hmut.2.1 tb hne)

theorem readVal_eq_of_memMutRange_disj_u {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {lo hi : Nat} {blk : Block} {pOff : Int64} {k : IntKind}
    (hmut : MemMutRange m1 m2 b lo hi) (hb : m1.blocks b = some blk)
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + k.bytes ≤ blk.size)
    (hdisj : hi ≤ pOff.toInt.toNat ∨ pOff.toInt.toNat + k.bytes ≤ lo) :
    Sem.readVal tags m2 b pOff (.int k) = Sem.readVal tags m1 b pOff (.int k) := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hin : Mem.inBounds blk pOff k.bytes = true := inBounds_iff.mpr ⟨hp0, hp_sz⟩
  have hin' : Mem.inBounds blk' pOff k.bytes = true := by simpa [Mem.inBounds, hmeta.1] using hin
  have hrb : m2.readBytes b pOff k.bytes = m1.readBytes b pOff k.bytes := by
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega)
  have hal_eq : Mem.isAligned blk' pOff k.align = Mem.isAligned blk pOff k.align := by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
  congr 2; funext _; rw [hrb]

theorem SlotValid.of_memMut_slot_ne {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {cap wIdx idx root used : Nat} {isDist : Bool}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 tb (toff.toInt.toNat + 4 * wIdx) (toff.toInt.toNat + 4 * (wIdx + 1)))
    (hidx : idx < cap) (hne : idx ≠ wIdx)
    (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  have hbin := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have h0 : (Int64.ofInt (toff.toInt + 4 * idx)).toInt = toff.toInt + 4 * idx :=
    int64_ofInt_toInt (by omega) (by omega)
  have h1 : (Int64.ofInt (toff.toInt + 4 * idx + 1)).toInt = toff.toInt + 4 * idx + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h2 : (Int64.ofInt (toff.toInt + 4 * idx + 2)).toInt = toff.toInt + 4 * idx + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  rcases h with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
  refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h0]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r0
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h1]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r1
  · rw [readVal_eq_of_memMutRange_disj_u hmut hb (by rw [h2]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)
      (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact r2

theorem readBytes_u8_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : BitVec IntKind.u8.bits}
    (hr : Sem.readVal tags m b off (.int .u8) = some (.int .u8 v)) :
    ∃ byte : MemByte, m.readBytes b off 1 = some [byte] ∧ Mem.decodeInt .u8 [byte] = some v := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    simp only [hb] at hr
    cases hal : Mem.isAligned blk off IntKind.u8.align with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      have hbytes1 : IntKind.u8.bytes = 1 := rfl
      rw [hbytes1] at hr
      cases hrb : m.readBytes b off 1 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hdec : Mem.decodeInt .u8 bs with
        | none => simp [hdec] at hr
        | some bv =>
          simp only [hdec, Option.some.injEq, Val.int.injEq] at hr
          rcases hr with ⟨_, heqv⟩
          have heq : bv = v := by simpa using heqv
          subst heq
          have hlen : bs.length = 1 := by
            unfold Mem.decodeInt at hdec
            cases hl : (bs.length == IntKind.u8.bytes) with
            | false => simp [hl, guard, failure, Option.bind] at hdec
            | true => exact eq_of_beq hl
          match bs, hlen with
          | [x], _ => exact ⟨x, rfl, hdec⟩

theorem readBytes_u16_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : BitVec IntKind.u16.bits}
    (hr : Sem.readVal tags m b off (.int .u16) = some (.int .u16 v)) :
    ∃ b0 b1 : MemByte, m.readBytes b off 2 = some [b0, b1] ∧ Mem.decodeInt .u16 [b0, b1] = some v := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with
  | none => simp [hb] at hr
  | some blk =>
    simp only [hb] at hr
    cases hal : Mem.isAligned blk off IntKind.u16.align with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      have hbytes2 : IntKind.u16.bytes = 2 := rfl
      rw [hbytes2] at hr
      cases hrb : m.readBytes b off 2 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hdec : Mem.decodeInt .u16 bs with
        | none => simp [hdec] at hr
        | some bv =>
          simp only [hdec, Option.some.injEq, Val.int.injEq] at hr
          rcases hr with ⟨_, heqv⟩
          have heq : bv = v := by simpa using heqv
          subst heq
          have hlen : bs.length = 2 := by
            unfold Mem.decodeInt at hdec
            cases hl : (bs.length == IntKind.u16.bytes) with
            | false => simp [hl, guard, failure, Option.bind] at hdec
            | true => exact eq_of_beq hl
          match bs, hlen with
          | [x, y], _ => exact ⟨x, y, rfl, hdec⟩

/-- Aggregate copy of a fully initialized `code` struct `here` into slot `idx < cap` of table `(tb, toff)`. -/
theorem code_copy_agg {tags : TypeEnv} {m : Mem}
    {hereBid tb : BlockId} {toff : Int64} {cap idx : Nat}
    {op bits : BitVec 8} {val : BitVec 16} {vals : FieldVals}
    (hhere : StructAt tags m hereBid 0 codeCTySchema true vals)
    (hop : vals "op" = some (.int .u8 op))
    (hbits : vals "bits" = some (.int .u8 bits))
    (hval : vals "val" = some (.int .u16 val))
    (htbl : ArraySlice tags m tb toff codeCTy cap true)
    (hidx : idx < cap) :
    ∃ (bs : List MemByte) (m' : Mem),
      m.readBytes hereBid 0 4 = some bs ∧
      bs.length = 4 ∧
      m.writeBytes tb (Int64.ofInt (toff.toInt + 4 * idx)) bs = some m' ∧
      MemMutRange m m' tb (toff.toInt.toNat + 4 * idx) (toff.toInt.toNat + 4 * (idx + 1)) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx)) (.int .u8) = some (.int .u8 op) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + 1)) (.int .u8) = some (.int .u8 bits) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) = some (.int .u16 val) := by
  have hr_op := hhere.readField (fld := "op") (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl hop
  have hr_bits := hhere.readField (fld := "bits") (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl hbits
  have hr_val := hhere.readField (fld := "val") (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl hval
  obtain ⟨b0, hrb0, hdec0⟩ := readBytes_u8_of_readVal hr_op
  obtain ⟨b1, hrb1, hdec1⟩ := readBytes_u8_of_readVal hr_bits
  obtain ⟨b2, b3, hrb23, hdec23⟩ := readBytes_u16_of_readVal hr_val
  rcases hhere.cell with ⟨hblk, hhblk, _, hhin, _⟩
  have hhinB := inBounds_iff.mp hhin
  have hi0 : (0 : Int64).toInt = 0 := rfl
  have hi1 : (1 : Int64).toInt = 1 := rfl
  have hi2 : (2 : Int64).toInt = 2 := rfl
  have h0_eq : Int64.ofInt ((0 : Int64).toInt + (0 : Nat)) = 0 := rfl
  have h1_eq : Int64.ofInt ((0 : Int64).toInt + (1 : Nat)) = 1 := rfl
  have h2_eq : Int64.ofInt ((0 : Int64).toInt + (2 : Nat)) = 2 := rfl
  rw [h0_eq] at hrb0; rw [h1_eq] at hrb1; rw [h2_eq] at hrb23
  have hrng1 : List.range 1 = [0] := rfl
  have hrng2 : List.range 2 = [0, 1] := rfl
  have hrng4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hb0_eq : hblk.bytes 0 = b0 := by
    have hin0 : Mem.inBounds hblk 0 1 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin0, hi0, hrng1] at hrb0
    simpa using Option.some.inj hrb0
  have hb1_eq : hblk.bytes 1 = b1 := by
    have hin1 : Mem.inBounds hblk 1 1 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin1, hi1, hrng1] at hrb1
    simpa using Option.some.inj hrb1
  have hb23_eq : hblk.bytes 2 = b2 ∧ hblk.bytes 3 = b3 := by
    have hin2 : Mem.inBounds hblk 2 2 = true := inBounds_iff.mpr ⟨by omega, by dsimp [codeCTySchema] at hhinB; omega⟩
    rw [readBytes_of_bounds hhblk hin2, hi2, hrng2] at hrb23
    have hinj := Option.some.inj hrb23
    simpa using hinj
  have hrb4 : m.readBytes hereBid 0 4 = some [b0, b1, b2, b3] := by
    have hhin4 : Mem.inBounds hblk 0 4 = true := hhin
    rw [readBytes_of_bounds hhblk hhin4, hi0, hrng4]
    apply congrArg some
    simp [hb0_eq, hb1_eq, hb23_eq.1, hb23_eq.2]
  rcases htbl.blkProps with ⟨tblk, htblk, htrw, htin, htal⟩
  have hperm := htrw rfl
  have htinB := inBounds_iff.mp htin
  rw [sizeofTy_codeCTy] at htinB htin
  rw [alignofTy_codeCTy] at htal
  have hszlt := tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmul : 4 * idx + 4 ≤ cap * 4 := by omega
  have hlt63_0 : toff.toInt + 4 * (idx : Int) < 2 ^ 63 := by omega
  have hlt63_1 : toff.toInt + 4 * (idx : Int) + 1 < 2 ^ 63 := by omega
  have hlt63_2 : toff.toInt + 4 * (idx : Int) + 2 < 2 ^ 63 := by omega
  have ho0 : (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt = toff.toInt + 4 * (idx : Int) :=
    int64_ofInt_toInt (by omega) hlt63_0
  have ho1 : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)).toInt = toff.toInt + 4 * (idx : Int) + 1 :=
    int64_ofInt_toInt (by omega) hlt63_1
  have ho2 : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt = toff.toInt + 4 * (idx : Int) + 2 :=
    int64_ofInt_toInt (by omega) hlt63_2
  have hin4 : Mem.inBounds tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 4 = true :=
    inBounds_iff.mpr ⟨by omega, by omega⟩
  have hwb_ex : ∃ m', m.writeBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int))) [b0, b1, b2, b3] = some m' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [htblk] at hnone; cases hnone
    · next blk hblk =>
      rw [htblk, Option.some.injEq] at hblk; subst hblk
      simp only [hperm, beq_self_eq_true, List.length_cons, List.length_nil, hin4, Bool.and_self, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨m', hwb⟩ := hwb_ex
  have hblk' := writeBytes_blocks_eq htblk hwb
  have hmut : MemMutRange m m' tb (toff.toInt.toNat + 4 * idx) (toff.toInt.toNat + 4 * (idx + 1)) :=
    MemMutRange.of_blockWrittenAt (bs := [b0, b1, b2, b3]) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (by rw [ho0]; omega) (Nat.le_refl _)
      (by simp; omega)
      (fun blk0 hb0 => by rw [htblk, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl tblk, fun _ => rfl⟩⟩)
  have hbase_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat = toff.toInt.toNat + 4 * idx := by omega
  have hbase1_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)).toInt.toNat = toff.toInt.toNat + 4 * idx + 1 := by omega
  have hbase2_nat : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt.toNat = toff.toInt.toNat + 4 * idx + 2 := by omega
  have hrb0' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = some [b0] := by
    have hin1' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin1', hrng1]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase_nat]
    simp
  have hrb1' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = some [b1] := by
    have hin1' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin1', hrng1]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase1_nat, hbase_nat]
    simp
  have hrb2' : m'.readBytes tb (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = some [b2, b3] := by
    have hin2' : Mem.inBounds _ (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = true :=
      inBounds_iff.mpr ⟨by omega, by change _ ≤ tblk.size; omega⟩
    rw [readBytes_of_bounds hblk' hin2', hrng2]
    apply congrArg some
    dsimp only [List.map]
    rw [hbase2_nat, hbase_nat]
    have hle2 : toff.toInt.toNat + 4 * idx ≤ toff.toInt.toNat + 4 * idx + 2 + 0 := by omega
    have hlt2 : toff.toInt.toNat + 4 * idx + 2 + 0 < toff.toInt.toNat + 4 * idx + [b0, b1, b2, b3].length := by simp
    have hle3 : toff.toInt.toNat + 4 * idx ≤ toff.toInt.toNat + 4 * idx + 2 + 1 := by omega
    have hlt3 : toff.toInt.toNat + 4 * idx + 2 + 1 < toff.toInt.toNat + 4 * idx + [b0, b1, b2, b3].length := by simp
    have hd2 : toff.toInt.toNat + 4 * idx + 2 + 0 - (toff.toInt.toNat + 4 * idx) = 2 := by omega
    have hd3 : toff.toInt.toNat + 4 * idx + 2 + 1 - (toff.toInt.toNat + 4 * idx) = 3 := by omega
    simp only [hle2, hlt2, hle3, hlt3, hd2, hd3, and_self, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hal0' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 1 = true :=
    isAligned_one (by omega)
  have hal1' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 1)) 1 = true :=
    isAligned_one (by omega)
  have hal2' : Mem.isAligned
      { size := tblk.size, align := tblk.align, perm := tblk.perm, kind := tblk.kind,
        baseAddr := tblk.baseAddr,
        bytes := fun i =>
          if (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat ≤ i ∧
              i < (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat + [b0, b1, b2, b3].length then
            [b0, b1, b2, b3][i - (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt.toNat]?.getD .undef
          else tblk.bytes i,
        sizeLt := tblk.sizeLt, alignPos := tblk.alignPos, baseAligned := tblk.baseAligned }
      (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)) 2 = true := by
    rw [isAligned_iff] at htal ⊢
    refine ⟨by omega, by decide, ?_⟩
    rw [hbase2_nat]
    change (tblk.baseAddr.toNat + (toff.toInt.toNat + 4 * idx + 2)) % 2 = 0
    omega
  have hbytes1 : IntKind.u8.bytes = 1 := rfl
  have hbytes2 : IntKind.u16.bytes = 2 := rfl
  have halign1 : IntKind.u8.align = 1 := rfl
  have halign2 : IntKind.u16.align = 2 := rfl
  refine ⟨[b0, b1, b2, b3], m', hrb4, rfl, hwb, hmut, ?_, ?_, ?_⟩
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes1, halign1, hblk', hal0', guard_true,
      hrb0', hdec0, bind, Option.bind, pure, Pure.pure]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes1, halign1, hblk', hal1', guard_true,
      hrb1', hdec1, bind, Option.bind, pure, Pure.pure]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hbytes2, halign2, hblk', hal2', guard_true,
      hrb2', hdec23, bind, Option.bind, pure, Pure.pure]

theorem arraySlice_of_allocAt_u16 {tags : TypeEnv} {m : Mem} {bid : BlockId}
    (hle : m.nextBlock ≤ bid) {n : Nat} {base : UInt64} {kind : AllocKind} {init : Nat → MemByte}
    (hsz : max 1 (sizeofTy tags (.array (.int .u16) (some n))) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags (.array (.int .u16) (some n))))
    (hba : base.toNat % max 1 (alignofTy tags (.array (.int .u16) (some n))) = 0) :
    let m' := allocAt m bid hle (max 1 (sizeofTy tags (.array (.int .u16) (some n))))
      (max 1 (alignofTy tags (.array (.int .u16) (some n)))) .rw kind base init hsz hal hba
    ArraySlice tags m' bid 0 (.int .u16) n true := by
  intro m'
  have hm' := allocAt_blocks_eq m bid hle _ _ .rw kind base init hsz hal hba
  have hsz_u16 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal_u16 : alignofTy tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  have hsz_arr : sizeofTy tags (.array (.int .u16) (some n)) = n * 2 := by
    unfold sizeofTy sizeofAux; rw [sizeofAux_int]; rfl
  have hal_arr : alignofTy tags (.array (.int .u16) (some n)) = 2 := by
    unfold alignofTy alignofAux; rw [alignofAux_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz_u16, hal_u16]; exact Nat.dvd_refl 2, ⟨_, hm', fun _ => rfl, ?_, ?_⟩⟩
  · rw [inBounds_iff]
    refine ⟨by decide, ?_⟩
    change (0 : Int64).toInt.toNat + n * sizeofTy tags (.int .u16) ≤
      max 1 (sizeofTy tags (.array (.int .u16) (some n)))
    rw [hsz_u16, hsz_arr]
    have h0 : (0 : Int64).toInt.toNat = 0 := rfl
    rw [h0, Nat.zero_add]
    exact Nat.le_max_right 1 (n * 2)
  · rw [isAligned_iff]
    refine ⟨by decide, by omega, ?_⟩
    change (base.toNat + (0 : Int64).toInt.toNat) % alignofTy tags (.int .u16) = 0
    rw [hal_u16]
    have h0 : (0 : Int64).toInt.toNat = 0 := rfl
    rw [h0, Nat.add_zero]
    have hba' : base.toNat % max 1 2 = 0 := hal_arr ▸ hba
    exact hba'

theorem freeStack_three_localEffect {m_init m_base m : Mem} {os : OSState}
    {b1 b2 b3 : BlockId} {mr : List (BlockId × Nat × Nat)}
    (hslot : StackSlotExt [b3, b2, b1] m_init m_base)
    (heff : LocalEffect m_base m os os mr (fun b => b = b1 ∨ b = b2 ∨ b = b3)
      (fun _ => False) (fun _ => False)) :
    LocalEffect m_init (m.freeStack [b3, b2, b1]) os os mr
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hfree_eq_drop : m.freeStack [b3, b2, b1] = dropBlks m [b3, b2, b1] := by
    have hstk_cur : ∀ b ∈ ([b3, b2, b1] : List BlockId),
        ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack := by
      intro b hb
      obtain ⟨blk0, hb0, hk0⟩ := hslot.is_stack b hb
      have hmb : b = b1 ∨ b = b2 ∨ b = b3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp
      obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 b blk0 hb0 (Or.inr hmb) id
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hk0⟩
    cases m with
    | mk blocks nextBlock fresh =>
      simp only [Mem.freeStack, dropBlks]
      congr 1
      funext b
      by_cases hmem : b ∈ ([b3, b2, b1] : List BlockId)
      · obtain ⟨blk, hb, hk⟩ := hstk_cur b hmem
        have hb' : blocks b = some blk := hb
        simp [hmem, hb', hk]
      · simp [hmem]
  rw [hfree_eq_drop]
  have hd := heff.post_drop hslot (fun _ _ => id)
  rcases hd with ⟨hnext, hos, hpres, hmut, hfr, hall⟩
  have hnone_b : ∀ b, (b = b1 ∨ b = b2 ∨ b = b3) → m_init.blocks b = none := fun b hb =>
    hslot.abs_clean b (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases hb with rfl | rfl | rfl <;> simp)
  refine ⟨hnext, hos, ?_, ?_, hfr, hall⟩
  · intro b hs hnt _ hnf
    have hnm : ¬ (b = b1 ∨ b = b2 ∨ b = b3) := by
      intro hm; rw [hnone_b b hm] at hs; cases hs
    exact hpres b hs hnt hnm hnf
  · intro b blk hb htm hnf
    have hnm : ¬ (b = b1 ∨ b = b2 ∨ b = b3) := by
      intro hm; rw [hnone_b b hm] at hb; cases hb
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb (htm.imp id (fun hf => False.elim hf)) hnf
    exact ⟨blk', hb', hmeta, fun _ i hni => hbytes hnm i hni⟩

/-- Byte-range mutation list for `inflate_table`. -/
def inflateTableMutRanges (tpb bpb tb wb : BlockId) (tpo bpo toff woff : Int64) (cap : Nat) :
    List (BlockId × Nat × Nat) :=
  [(tpb, tpo.toInt.toNat, tpo.toInt.toNat + 8),
   (bpb, bpo.toInt.toNat, bpo.toInt.toNat + 4),
   (tb, toff.toInt.toNat, toff.toInt.toNat + 4 * cap),
   (wb, woff.toInt.toNat, woff.toInt.toNat + 2 * 288)]

theorem mem_mutRanges_tpb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap : Nat} :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tpb ∧
    ∀ i, tpo.toInt.toNat ≤ i → i < tpo.toInt.toNat + 8 →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tpb i :=
  ⟨⟨_, List.mem_cons_self .., rfl⟩, fun _ h1 h2 => ⟨_, List.mem_cons_self .., rfl, h1, h2⟩⟩

theorem mem_mutRanges_bpb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap : Nat} :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) bpb ∧
    ∀ i, bpo.toInt.toNat ≤ i → i < bpo.toInt.toNat + 4 →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) bpb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩,
   fun _ h1 h2 => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, h1, h2⟩⟩

theorem mem_mutRanges_tb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap lo hi : Nat}
    (h1 : toff.toInt.toNat ≤ lo) (h2 : hi ≤ toff.toInt.toNat + 4 * cap) :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tb ∧
    ∀ i, lo ≤ i → i < hi →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) tb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩,
   fun _ ha hb => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
     rfl, Nat.le_trans h1 ha, Nat.lt_of_lt_of_le hb h2⟩⟩

theorem mem_mutRanges_wb {tpb bpb tb wb : BlockId} {tpo bpo toff woff : Int64} {cap lo hi : Nat}
    (h1 : woff.toInt.toNat ≤ lo) (h2 : hi ≤ woff.toInt.toNat + 2 * 288) :
    TouchesBlock (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) wb ∧
    ∀ i, lo ≤ i → i < hi →
      InMutRanges (inflateTableMutRanges tpb bpb tb wb tpo bpo toff woff cap) wb i :=
  ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl⟩,
   fun _ ha hb => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
     rfl, Nat.le_trans h1 ha, Nat.lt_of_lt_of_le hb h2⟩⟩

theorem readVal_eq_of_bytes_eq {tags : TypeEnv} {m1 m2 : Mem}
    {b : BlockId} {blk1 blk2 : Block} {off : Int64} {ty : CTy}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hmeta : BlockMetaEq blk1 blk2)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk1.size)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty →
      blk2.bytes i = blk1.bytes i) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m2.readBytes b off len = m1.readBytes b off len := by
    intro len hlen
    have hin : Mem.inBounds blk1 off len = true := inBounds_iff.mpr ⟨h0, by omega⟩
    have hin' : Mem.inBounds blk2 off len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb2 hin', readBytes_of_bounds hb1 hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (off.toInt.toNat + i) (by omega) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  match hu : ty.unqual with
  | CTy.int k =>
    have hszk : k.bytes ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | CTy.ptr _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | CTy.array _ _ => rfl
  | CTy.enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hszk : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hszk]
  | CTy.fnPtr _ _ _ =>
    have hszp : 8 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hszp]
  | CTy.bitField base w sh =>
    have hszbf : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hszbf]
  | CTy.vaList =>
    have hszv : 24 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hszv]
  | CTy.bool =>
    have hszb : 1 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hszb]
  | CTy.flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hszf : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb1, hb2, hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hszf]
  | CTy.void | CTy.const_ _ | CTy.structTy _ | CTy.unionTy _
  | CTy.anonStruct _ | CTy.anonUnion _ | CTy.typedef _ _
  | CTy.aligned _ _ | CTy.atomic _ | CTy.int128 _ | CTy.vector _ _ => rfl

theorem readVal_eq_of_localEffect_disj {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {blk : Block} {off : Int64} {ty : CTy}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (hb : m1.blocks b = some blk) (hnm : ¬ mb b)
    (h0 : 0 ≤ off.toInt) (hsz : off.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + sizeofTy tags ty → ¬ InMutRanges mr b i) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases ht : TouchesBlock mr b
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut b blk hb (Or.inl ht) id
    exact readVal_eq_of_bytes_eq hb hb' hmeta h0 hsz (fun i h1 h2 => hbytes hnm i (hdisj i h1 h2))
  · exact readVal_eq_of_blocks_eq tags (hpres b (by simp [hb]) ht hnm id) off ty

theorem readVal_eq_of_memMutRange_disj_bytes {tags : TypeEnv} {m1 m2 : Mem}
    {b1 b2 : BlockId} {blk1 : Block} {off1 off2 : Int64} {len1 len2 lo hi : Nat} {pOff : Int64} {ty : CTy}
    (hmut : MemMutRange m1 m2 b2 lo hi)
    (hb1 : m1.blocks b1 = some blk1)
    (hdisj : DisjointByteRanges b1 off1 len1 b2 off2 len2)
    (h0_1 : 0 ≤ off1.toInt) (h0_2 : 0 ≤ off2.toInt)
    (hlo : off2.toInt.toNat ≤ lo) (hhi : hi ≤ off2.toInt.toNat + len2)
    (hp0 : 0 ≤ pOff.toInt)
    (hsub1 : off1.toInt.toNat ≤ pOff.toInt.toNat)
    (hsub2 : pOff.toInt.toNat + sizeofTy tags ty ≤ off1.toInt.toNat + len1)
    (hin1 : off1.toInt.toNat + len1 ≤ blk1.size) :
    Sem.readVal tags m2 b1 pOff ty = Sem.readVal tags m1 b1 pOff ty := by
  by_cases hbe : b1 = b2
  · subst hbe
    have hdisj_int : off1.toInt + (len1 : Int) ≤ off2.toInt ∨ off2.toInt + (len2 : Int) ≤ off1.toInt := by
      rcases hdisj with hne | h | h
      · exact False.elim (hne rfl)
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨blk2, hb2, hmeta, hbytes⟩ := hmut.2.2 blk1 hb1
    exact readVal_eq_of_bytes_eq hb1 hb2 hmeta hp0 (by omega)
      (fun i h1 h2 => hbytes i (by omega))
  · exact readVal_eq_of_blocks_eq tags (hmut.2.1 b1 hbe) pOff ty

theorem arraySlice_of_localEffect {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {off : Int64} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (ha : ArraySlice tags m1 b off elemTy count reqRW) :
    ArraySlice tags m2 b off elemTy count reqRW := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm id
    refine ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd,
      ⟨blk', hb', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩⟩
    · simpa [Mem.inBounds, hmeta.1] using hin
    · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hnot := not_or.mp htm
    exact ha.of_blocks_eq (hpres b (by simp [hb]) hnot.1 hnot.2 id)

theorem typedCell_of_localEffect {tags : TypeEnv} {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {b : BlockId} {off : Int64} {ty : CTy}
    (heff : LocalEffect m1 m2 os1 os2 mr mb (fun _ => False) (fun _ => False))
    (htc : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  rcases heff with ⟨_, _, hpres, hmut, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hmut b blk hb htm id
    refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.symm ▸ hperm, ?_, ?_⟩
    · simpa [Mem.inBounds, hmeta.1] using hin
    · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hnot := not_or.mp htm
    exact ⟨b, off, blk, rfl, (hpres b (by simp [hb]) hnot.1 hnot.2 id).trans hb, hperm, hin, hal⟩

theorem arraySlice_write_u16 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {count idx : Nat} (ha : ArraySlice tags m b off (.int .u16) count true)
    (hidx : idx < count) (v : BitVec IntKind.u16.bits) :
    ∃ m',
      Sem.writeVal m b (Int64.ofInt (off.toInt + 2 * idx)) (.int .u16) (.int .u16 v) = some m' ∧
      ArraySlice tags m' b off (.int .u16) count true ∧
      MemMutRange m m' b (off.toInt.toNat + 2 * idx) (off.toInt.toNat + 2 * (idx + 1)) ∧
      Sem.readVal tags m' b (Int64.ofInt (off.toInt + 2 * idx)) (.int .u16) = some (.int .u16 v) ∧
      ∀ j < count, j ≠ idx →
        Sem.readVal tags m' b (Int64.ofInt (off.toInt + 2 * j)) (.int .u16) =
          Sem.readVal tags m b (Int64.ofInt (off.toInt + 2 * j)) (.int .u16) := by
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  obtain ⟨m', hwr, ha', hmut, hrd⟩ := ha.writeElem_scalar hidx rfl ⟨v, rfl⟩
  rw [hsz2] at hwr hmut hrd
  have heq_mul : ∀ k : Nat, (k : Int) * (2 : Nat) = 2 * (k : Int) := fun k => by omega
  have heq_mul_nat : ∀ k : Nat, k * 2 = 2 * k := fun k => Nat.mul_comm k 2
  rw [heq_mul idx] at hwr hrd
  rw [heq_mul_nat idx, heq_mul_nat (idx + 1)] at hmut
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  rw [hsz2] at hin
  have hinB := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  refine ⟨m', hwr, ha', hmut, hrd, fun j hj hne => ?_⟩
  have hlt63 : off.toInt + 2 * (j : Int) < 2 ^ 63 := by omega
  have hoj : (Int64.ofInt (off.toInt + 2 * (j : Int))).toInt = off.toInt + 2 * (j : Int) :=
    int64_ofInt_toInt (by omega) hlt63
  exact readVal_eq_of_memMutRange_disj_u hmut hb (by rw [hoj]; omega)
    (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)
    (by rw [hoj]; simp only [IntKind.bytes, IntKind.bits]; omega)

theorem writeVal_u16_of_i32 {m : Mem} {b : BlockId} {off : Int64} {v32 : BitVec IntKind.i32.bits} :
    Sem.writeVal m b off (.int .u16) (.int .i32 v32) =
      Sem.writeVal m b off (.int .u16) (.int .u16 (BitVec.ofInt IntKind.u16.bits v32.toInt)) := by
  have hs32 : IntKind.i32.signed = true := rfl
  have hs16 : IntKind.u16.signed = false := rfl
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, CTy.unqual, CTy.intKind?,
    Sem.valAsInt?, hs32, hs16, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  congr 1; funext blk; congr 1; funext _
  have hEq : BitVec.ofInt IntKind.u16.bits ((BitVec.ofInt IntKind.u16.bits v32.toInt).toNat : Int) =
      BitVec.ofInt IntKind.u16.bits v32.toInt := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hEq]

theorem typedCell_write_ptr {tags : TypeEnv} {m : Mem} {b pb : BlockId} {off poff : Int64} {el : CTy}
    (htc : TypedCell tags m (.ptr b off) (.ptr el)) :
    ∃ m',
      Sem.writeVal m b off (.ptr el) (.ptr pb poff) = some m' ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) ∧
      Sem.readVal tags m' b off (.ptr el) = some (.ptr pb poff) := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .ptr el) rfl hb hperm hin hal (Or.inr ⟨pb, poff, rfl⟩)
  have hsz8 : sizeofTy tags (.ptr el) = 8 := by rw [sizeofTy_ptr]
  have hblk' := writeBytes_blocks_eq hb hwb
  have hinB := inBounds_iff.mp hin
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 8) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (Int.toNat_of_nonneg hinB.1).symm (Nat.le_refl _)
      (by rw [hbs_len, hsz8]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  exact ⟨m', hwr, hmut, hrd⟩

theorem typedCell_write_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    (htc : TypedCell tags m (.ptr b off) (.int .u32)) (v : BitVec IntKind.u32.bits) :
    ∃ m',
      Sem.writeVal m b off (.int .u32) (.int .u32 v) = some m' ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 4) ∧
      Sem.readVal tags m' b off (.int .u32) = some (.int .u32 v) := by
  rcases htc with ⟨b', off', blk, hpt, hb, hperm, hin, hal⟩
  injection hpt with h1 h2; subst h1 h2
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .int .u32) rfl hb hperm hin hal ⟨v, rfl⟩
  have hsz4 : sizeofTy tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hblk' := writeBytes_blocks_eq hb hwb
  have hinB := inBounds_iff.mp hin
  have hmut : MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + 4) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (Int.toNat_of_nonneg hinB.1).symm (Nat.le_refl _)
      (by rw [hbs_len, hsz4]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩)
  exact ⟨m', hwr, hmut, hrd⟩

end MemHelpers

/-! ## Section 4 — `inflate_table` Context, Frame, Postcondition Builders, and VCGen Proof -/

section InflateTable

abbrev codetypeTy : CTy := .typedef "codetype" (.int .u32)

/-- Pure mathematical symbol length function extracted from `lens[0..codes-1]`. -/
noncomputable def lenFn (tags : TypeEnv) (m : Mem) (lb : BlockId) (loff : Int64)
    (codes : Nat) (i : Nat) : Nat :=
  if i < codes then
    match Sem.readVal tags m lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) with
    | some (.int .u16 v) => v.toNat
    | _ => 0
  else 0

/-- Immutable execution context unpacked from `InflateTablePre` and `InitLibzAllProps`. -/
structure TableCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m_init : Mem) (os : OSState) where
  h : InitLibzAllProps prog gEnv m0 os0
  hlib : LibGlobalsOk prog gEnv m0 os0 m_init os
  typeCode : BitVec 32
  codesVal : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  tb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  toff : Int64
  woff : Int64
  lblk : Block
  tpblk : Block
  bpblk : Block
  tblk : Block
  wblk : Block
  cap : Nat
  root0 : Nat
  htc_le : typeCode.toNat ≤ 2
  hcodes0 : typeCode.toNat = 0 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 19
  hcodes1 : typeCode.toNat = 1 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 286
  hcodes2 : typeCode.toNat = 2 → 1 ≤ codesVal.toNat ∧ codesVal.toNat ≤ 32
  hr0_0 : typeCode.toNat = 0 → 4 ≤ root0
  hr0_1 : typeCode.toNat = 1 → 8 ≤ root0
  hr0_2 : typeCode.toNat = 2 → 5 ≤ root0
  h1_r0 : 1 ≤ root0
  hr0_15 : root0 ≤ 15
  hlb_blk : m_init.blocks lb = some lblk
  hlb_inB : Mem.inBounds lblk loff (2 * codesVal.toNat) = true
  hlb_al : Mem.isAligned lblk loff 2 = true
  hlens_rd : ∀ i < codesVal.toNat, ∃ v : BitVec 16,
    Sem.readVal prog.tags m_init lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) = some (.int .u16 v) ∧
    v.toNat ≤ (if typeCode.toNat = 0 then 7 else 15)
  htc_tpb : TypedCell prog.tags m_init (.ptr tpb tpo) huffCodeCTy.ptr
  htpb_blk : m_init.blocks tpb = some tpblk
  htpb_rw : tpblk.perm = .rw
  htpb_inB : Mem.inBounds tpblk tpo 8 = true
  htpb_rd : Sem.readVal prog.tags m_init tpb tpo huffCodeCTy.ptr = some (.ptr tb toff)
  htb_blk : m_init.blocks tb = some tblk
  htb_rw : tblk.perm = .rw
  hcap_min : inflateTableMinCap typeCode.toNat ≤ cap
  htb_inB : Mem.inBounds tblk toff (4 * cap) = true
  htb_al : Mem.isAligned tblk toff 2 = true
  htc_bpb : TypedCell prog.tags m_init (.ptr bpb bpo) (.int .u32)
  hbpb_blk : m_init.blocks bpb = some bpblk
  hbpb_rw : bpblk.perm = .rw
  hbpb_inB : Mem.inBounds bpblk bpo 4 = true
  hbpb_rd : Sem.readVal prog.tags m_init bpb bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 root0))
  hwb_blk : m_init.blocks wb = some wblk
  hwb_rw : wblk.perm = .rw
  hwb_inB : Mem.inBounds wblk woff (2 * 288) = true
  hwb_al : Mem.isAligned wblk woff 2 = true
  hdisj_tp_bp : DisjointByteRanges tpb tpo 8 bpb bpo 4
  hdisj_tp_tb : DisjointByteRanges tpb tpo 8 tb toff (4 * cap)
  hdisj_tp_wb : DisjointByteRanges tpb tpo 8 wb woff (2 * 288)
  hdisj_bp_tb : DisjointByteRanges bpb bpo 4 tb toff (4 * cap)
  hdisj_bp_wb : DisjointByteRanges bpb bpo 4 wb woff (2 * 288)
  hdisj_tb_wb : DisjointByteRanges tb toff (4 * cap) wb woff (2 * 288)
  hdisj_lb_tp : DisjointByteRanges lb loff (2 * codesVal.toNat) tpb tpo 8
  hdisj_lb_bp : DisjointByteRanges lb loff (2 * codesVal.toNat) bpb bpo 4
  hdisj_lb_tb : DisjointByteRanges lb loff (2 * codesVal.toNat) tb toff (4 * cap)
  hdisj_lb_wb : DisjointByteRanges lb loff (2 * codesVal.toNat) wb woff (2 * 288)
  b_lb : BlockId
  b_le : BlockId
  b_db : BlockId
  b_de : BlockId
  blk_lb : Block
  blk_le : Block
  blk_db : Block
  blk_de : Block
  hfnst : prog.fnStatics "inflate_table" =
    [("dext", b_de, .array (.const_ (.int .u16)) (some 32)),
     ("dbase", b_db, .array (.const_ (.int .u16)) (some 32)),
     ("lext", b_le, .array (.const_ (.int .u16)) (some 31)),
     ("lbase", b_lb, .array (.const_ (.int .u16)) (some 31))]
  hm0_lb : m0.blocks b_lb = some blk_lb
  hro_lb : blk_lb.perm = .ro
  hsz_lb : blk_lb.size = 62
  hrd_lb : ∀ i < 31, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_lb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableLbaseVals[i]! ∧ bv.toNat ≤ 258
  hm0_le : m0.blocks b_le = some blk_le
  hro_le : blk_le.perm = .ro
  hsz_le : blk_le.size = 62
  hrd_le : ∀ i < 31, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_le (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableLextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 199
  hm0_db : m0.blocks b_db = some blk_db
  hro_db : blk_db.perm = .ro
  hsz_db : blk_db.size = 64
  hrd_db : ∀ i < 32, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_db (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableDbaseVals[i]! ∧ bv.toNat ≤ 24577
  hm0_de : m0.blocks b_de = some blk_de
  hro_de : blk_de.perm = .ro
  hsz_de : blk_de.size = 64
  hrd_de : ∀ i < 32, ∃ bv : BitVec 16,
    Sem.readVal prog.tags m0 b_de (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
    bv = BitVec.ofInt 16 inflateTableDextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 64
  /-- The proof runs at the minimum capacity, so the posts' footprint is caller-independent. -/
  hcap_eq : cap = inflateTableMinCap typeCode.toNat

private theorem disjointByteRanges_shrink {b1 b2 : BlockId} {o1 o2 : Int64} {l1 l2 l1' l2' : Nat}
    (h : DisjointByteRanges b1 o1 l1 b2 o2 l2) (h1 : l1' ≤ l1) (h2 : l2' ≤ l2) :
    DisjointByteRanges b1 o1 l1' b2 o2 l2' := by
  unfold DisjointByteRanges at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem TableCtx.of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} {args : List Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hpre : InflateTablePre prog gEnv m0 os0 m_init os args) :
    ∃ ctx : TableCtx prog gEnv m0 os0 m_init os,
      args = [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
        .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff] := by
  rcases hpre with ⟨hlib, tc, lensPtr, codesVal, tablePtr, bitsPtr, workPtr,
    lb, tpb, bpb, tb, wb, loff, tpo, bpo, toff, woff, tblk, wblk, cap, root0,
    rfl, htc_le, hc0, hc1, hc2, hr0, hr1, hr2, rfl, hread, ⟨lblk, hlb_blk, hlb_al⟩, hlens_rd,
    rfl, htc_tpb, htpb_rd, htb_blk, htb_rw, hcap_min, htb_inB, htb_al,
    rfl, htc_bpb, hbpb_rd, h1_r0, hr0_15,
    rfl, hwrite, hwb_blk, hwb_al,
    hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10⟩
  rcases hread with ⟨lb', loff', lblk', hlp, hlb_blk', hlb_inB', _⟩
  injection hlp with h1 h2; subst h1 h2
  rw [hlb_blk] at hlb_blk'; injection hlb_blk' with hle; subst hle
  rcases hwrite with ⟨wb', woff', wblk', hwp, hwb_blk', hwb_rw', hwb_inB'⟩
  injection hwp with h1 h2; subst h1 h2
  rw [hwb_blk] at hwb_blk'; injection hwb_blk' with hwe; subst hwe
  rcases htc_tpb with ⟨tpb', tpo', tpblk, htpp, htpb_blk, htpb_rw, htpb_inB, htpb_al⟩
  injection htpp with h1 h2; subst h1 h2
  rcases htc_bpb with ⟨bpb', bpo', bpblk, hbpp, hbpb_blk, hbpb_rw, hbpb_inB, hbpb_al⟩
  injection hbpp with h1 h2; subst h1 h2
  have hsz_ptr : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
  have hsz_u32 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  rcases h.inflate_table_statics_prop with ⟨b_lb, blk_lb, b_le, blk_le, b_db, blk_db, b_de, blk_de,
    hfnst, ⟨hm0_lb, hro_lb, _, hsz_lb, _, _, hrd_lb⟩,
    ⟨hm0_le, hro_le, _, hsz_le, _, _, hrd_le⟩,
    ⟨hm0_db, hro_db, _, hsz_db, _, _, hrd_db⟩,
    ⟨hm0_de, hro_de, _, hsz_de, _, _, hrd_de⟩⟩
  exact ⟨{
    h := h, hlib := hlib, typeCode := tc, codesVal := codesVal,
    lb := lb, tpb := tpb, bpb := bpb, tb := tb, wb := wb,
    loff := loff, tpo := tpo, bpo := bpo, toff := toff, woff := woff,
    lblk := lblk, tpblk := tpblk, bpblk := bpblk, tblk := tblk, wblk := wblk,
    cap := inflateTableMinCap tc.toNat, root0 := root0,
    htc_le := htc_le, hcodes0 := hc0, hcodes1 := hc1, hcodes2 := hc2,
    hr0_0 := hr0, hr0_1 := hr1, hr0_2 := hr2, h1_r0 := h1_r0, hr0_15 := hr0_15,
    hlb_blk := hlb_blk, hlb_inB := hlb_inB', hlb_al := hlb_al, hlens_rd := hlens_rd,
    htc_tpb := ⟨tpb, tpo, tpblk, rfl, htpb_blk, htpb_rw, htpb_inB, htpb_al⟩,
    htpb_blk := htpb_blk, htpb_rw := htpb_rw, htpb_inB := hsz_ptr ▸ htpb_inB, htpb_rd := htpb_rd,
    htb_blk := htb_blk, htb_rw := htb_rw, hcap_min := Nat.le_refl _,
    htb_inB := inBounds_mono htb_inB (by omega), htb_al := htb_al,
    htc_bpb := ⟨bpb, bpo, bpblk, rfl, hbpb_blk, hbpb_rw, hbpb_inB, hbpb_al⟩,
    hbpb_blk := hbpb_blk, hbpb_rw := hbpb_rw, hbpb_inB := hsz_u32 ▸ hbpb_inB, hbpb_rd := hbpb_rd,
    hwb_blk := hwb_blk, hwb_rw := hwb_rw', hwb_inB := hwb_inB', hwb_al := hwb_al,
    hdisj_tp_bp := hd1, hdisj_tp_tb := disjointByteRanges_shrink hd2 (Nat.le_refl _) (by omega),
    hdisj_tp_wb := hd3,
    hdisj_bp_tb := disjointByteRanges_shrink hd4 (Nat.le_refl _) (by omega), hdisj_bp_wb := hd5,
    hdisj_tb_wb := disjointByteRanges_shrink hd6 (by omega) (Nat.le_refl _),
    hdisj_lb_tp := hd7, hdisj_lb_bp := hd8,
    hdisj_lb_tb := disjointByteRanges_shrink hd9 (Nat.le_refl _) (by omega), hdisj_lb_wb := hd10,
    b_lb := b_lb, b_le := b_le, b_db := b_db, b_de := b_de,
    blk_lb := blk_lb, blk_le := blk_le, blk_db := blk_db, blk_de := blk_de,
    hfnst := hfnst,
    hm0_lb := hm0_lb, hro_lb := hro_lb, hsz_lb := hsz_lb, hrd_lb := hrd_lb,
    hm0_le := hm0_le, hro_le := hro_le, hsz_le := hsz_le, hrd_le := hrd_le,
    hm0_db := hm0_db, hro_db := hro_db, hsz_db := hsz_db, hrd_db := hrd_db,
    hm0_de := hm0_de, hro_de := hro_de, hsz_de := hsz_de, hrd_de := hrd_de,
    hcap_eq := rfl
  }, rfl⟩

namespace TableCtx

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_init : Mem} {os : OSState}

abbrev mutRanges (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    List (BlockId × Nat × Nat) :=
  inflateTableMutRanges ctx.tpb ctx.bpb ctx.tb ctx.wb ctx.tpo ctx.bpo ctx.toff ctx.woff ctx.cap

noncomputable def f (ctx : TableCtx prog gEnv m0 os0 m_init os) : Nat → Nat :=
  lenFn prog.tags m_init ctx.lb ctx.loff ctx.codesVal.toNat

theorem codes_bounds (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    1 ≤ ctx.codesVal.toNat ∧ ctx.codesVal.toNat ≤ 286 := by
  have hle := ctx.htc_le
  rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
    h0 | h1 | h2
  · have := ctx.hcodes0 h0; omega
  · exact ctx.hcodes1 h1
  · have := ctx.hcodes2 h2; omega

theorem cap_ge_400 (ctx : TableCtx prog gEnv m0 os0 m_init os) : 400 ≤ ctx.cap := by
  have hle := ctx.htc_le
  have hmin := ctx.hcap_min
  rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
    h0 | h1 | h2
  · rw [h0] at hmin; simp only [inflateTableMinCap] at hmin; omega
  · rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; omega
  · rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; omega

theorem f_spec (ctx : TableCtx prog gEnv m0 os0 m_init os) {i : Nat}
    (hi : i < ctx.codesVal.toNat) :
    Sem.readVal prog.tags m_init ctx.lb (Int64.ofInt (ctx.loff.toInt + 2 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (ctx.f i))) ∧
    ctx.f i ≤ (if ctx.typeCode.toNat = 0 then 7 else 15) := by
  obtain ⟨v, hrd, hle⟩ := ctx.hlens_rd i hi
  have hf_eq : ctx.f i = v.toNat := by
    unfold f lenFn; simp only [hi, ↓reduceIte]; rw [hrd]
    rfl
  rw [hf_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨hrd, hle⟩

theorem arraySlice_tb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.tb ctx.toff codeCTy ctx.cap true := by
  refine ⟨by rw [sizeofTy_codeCTy]; omega, by rw [alignofTy_codeCTy]; omega,
    by rw [sizeofTy_codeCTy, alignofTy_codeCTy]; decide,
    ⟨ctx.tblk, ctx.htb_blk, fun _ => ctx.htb_rw, ?_, ?_⟩⟩
  · rw [sizeofTy_codeCTy, Nat.mul_comm]; exact ctx.htb_inB
  · rw [alignofTy_codeCTy]; exact ctx.htb_al

theorem arraySlice_wb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.wb ctx.woff (.int .u16) 288 true := by
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal2 : alignofTy prog.tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz2, hal2]; decide,
    ⟨ctx.wblk, ctx.hwb_blk, fun _ => ctx.hwb_rw, ?_, ?_⟩⟩
  · rw [hsz2, Nat.mul_comm]; exact ctx.hwb_inB
  · rw [hal2]; exact ctx.hwb_al

theorem arraySlice_lb_init (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ArraySlice prog.tags m_init ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false := by
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hal2 : alignofTy prog.tags (.int .u16) = 2 := by rw [alignofTy_int]; rfl
  refine ⟨by omega, by omega, by rw [hsz2, hal2]; decide,
    ⟨ctx.lblk, ctx.hlb_blk, (fun h => by cases h), ?_, ?_⟩⟩
  · rw [hsz2, Nat.mul_comm]; exact ctx.hlb_inB
  · rw [hal2]; exact ctx.hlb_al

theorem mutRanges_rw (ctx : TableCtx prog gEnv m0 os0 m_init os) :
    ∀ b, TouchesBlock ctx.mutRanges b → ∃ blk, m_init.blocks b = some blk ∧ blk.perm = .rw := by
  intro b ⟨r, hr, hrb⟩
  simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb
  · exact ⟨ctx.tpblk, ctx.htpb_blk, ctx.htpb_rw⟩
  · exact ⟨ctx.bpblk, ctx.hbpb_blk, ctx.hbpb_rw⟩
  · exact ⟨ctx.tblk, ctx.htb_blk, ctx.htb_rw⟩
  · exact ⟨ctx.wblk, ctx.hwb_blk, ctx.hwb_rw⟩

theorem m_init_ro_static (ctx : TableCtx prog gEnv m0 os0 m_init os)
    {b : BlockId} {blk : Block} (hm0 : m0.blocks b = some blk) (hsz : blk.size ≠ 4) :
    m_init.blocks b = some blk :=
  BaseInv.global_block_eq_of_m0_size_ne ctx.h.base ctx.hlib.2.2 hm0 hsz

theorem libGlobalsOk_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False)) :
    LibGlobalsOk prog gEnv m0 os0 m_ret os :=
  localEffect_preserves_libGlobalsOk ctx.hlib heff fun b htm => by
    rcases htm with ht | hf
    · exact ctx.mutRanges_rw b ht
    · exact False.elim hf

theorem post_common_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False)) :
    LibGlobalsOk prog gEnv m0 os0 m_ret os ∧
    FramePreserved m_init m_ret (fun b => b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb) ∧
    StackPostPreserved m_init m_ret (fun b => b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb) ∧
    (∀ b ∈ [ctx.tpb, ctx.bpb, ctx.tb, ctx.wb], ∀ (off : Nat) (v : UInt8),
      ((b = ctx.tpb → (off : Int) < ctx.tpo.toInt ∨ ctx.tpo.toInt + 8 ≤ (off : Int)) ∧
       (b = ctx.bpb → (off : Int) < ctx.bpo.toInt ∨ ctx.bpo.toInt + 4 ≤ (off : Int)) ∧
       (b = ctx.tb → (off : Int) < ctx.toff.toInt ∨ ctx.toff.toInt + 4 * ctx.cap ≤ (off : Int)) ∧
       (b = ctx.wb → (off : Int) < ctx.woff.toInt ∨ ctx.woff.toInt + 2 * 288 ≤ (off : Int))) →
      (∃ blk, m_init.blocks b = some blk ∧ blk.bytes off = .byte v) →
      ∃ blk', m_ret.blocks b = some blk' ∧ blk'.bytes off = .byte v) := by
  have hcov : ∀ b, (TouchesBlock ctx.mutRanges b ∨ False) →
      b = ctx.tpb ∨ b = ctx.bpb ∨ b = ctx.tb ∨ b = ctx.wb := by
    intro b htm
    rcases htm with ⟨r, hr, hrb⟩ | hf
    · simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb <;> simp
    · exact False.elim hf
  refine ⟨ctx.libGlobalsOk_of_exit heff,
    localEffect_to_framePreserved heff hcov,
    LocalEffect.to_stackPostPreserved heff hcov, ?_⟩
  intro b hb off v hout ⟨blk, hblk, hbyte⟩
  have hni : ¬ InMutRanges ctx.mutRanges b off := by
    intro ⟨r, hr, hrb, hlo, hhi⟩
    simp only [mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb hlo hhi <;> subst hrb
    · have h0 := (inBounds_iff.mp ctx.htpb_inB).1; have := hout.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.hbpb_inB).1; have := hout.2.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.htb_inB).1; have := hout.2.2.1 rfl; omega
    · have h0 := (inBounds_iff.mp ctx.hwb_inB).1; have := hout.2.2.2 rfl; omega
  have ht : TouchesBlock ctx.mutRanges b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact mem_mutRanges_tpb.1
    · exact mem_mutRanges_bpb.1
    · exact (mem_mutRanges_tb (lo := ctx.toff.toInt.toNat) (hi := ctx.toff.toInt.toNat) (Nat.le_refl _) (by omega)).1
    · exact (mem_mutRanges_wb (lo := ctx.woff.toInt.toNat) (hi := ctx.woff.toInt.toNat) (Nat.le_refl _) (by omega)).1
  obtain ⟨blk', hblk', _, hbytes⟩ := heff.2.2.2.1 b blk hblk (Or.inl ht) id
  exact ⟨blk', hblk', (hbytes id off hni).trans hbyte⟩

theorem post_err_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    {r : BitVec 32} (hr : r.toInt = -1 ∨ r.toInt = 1)
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False))
    (htp_eq : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_eq : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0))) :
    FrozenInflateTablePost prog gEnv m0 os0 m_init os
      [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
       .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
      (.int .i32 r) m_ret os := by
  obtain ⟨hlib', hfp, hsp, hout⟩ := ctx.post_common_of_exit heff
  refine ⟨⟨rfl, hlib', r, rfl, by rcases hr with h | h <;> simp [h],
    ctx.typeCode, ctx.codesVal, .ptr ctx.lb ctx.loff, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff,
    ctx.cap, ctx.root0, rfl, rfl, rfl, rfl, ctx.htpb_rd, ctx.hbpb_rd, rfl, ctx.hcap_eq, hfp, hsp, hout,
    fun _ => ⟨htp_eq.trans ctx.htpb_rd.symm, hbp_eq.trans ctx.hbpb_rd.symm⟩,
    fun h0 => by rcases hr with h | h <;> omega⟩,
    ctx.typeCode, .ptr ctx.lb ctx.loff, ctx.codesVal, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, ctx.cap,
    rfl, rfl, ctx.htpb_rd, rfl, rfl, ctx.hcap_eq, heff⟩

theorem post_ok_of_exit (ctx : TableCtx prog gEnv m0 os0 m_init os) {m_ret : Mem}
    {newOff : Int64} {root' used : Nat}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False))
    (htp : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb newOff))
    (hbp : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root')))
    (hnewOff : newOff.toInt = ctx.toff.toInt + 4 * used)
    (h1r : 1 ≤ root') (hr0 : root' ≤ ctx.root0) (hr15 : root' ≤ 15)
    (hpow : 2 ^ root' ≤ used) (hcap : used ≤ ctx.cap)
    (hc0 : ctx.typeCode.toNat = 0 → used ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used ≤ 400)
    (hslots : ∀ i < used, SlotValid prog.tags m_ret ctx.tb ctx.toff root' used (decide (ctx.typeCode.toNat = 2)) i) :
    FrozenInflateTablePost prog gEnv m0 os0 m_init os
      [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
       .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
      (.int .i32 0) m_ret os := by
  obtain ⟨hlib', hfp, hsp, hout⟩ := ctx.post_common_of_exit heff
  have hu1732 : used ≤ 1732 := by
    have hle := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have := hc0 h0; omega
    · have := hc1 h1; omega
    · have := hc2 h2; omega
  have hctv : CodeTableValid prog.tags m_ret (.ptr ctx.tb ctx.toff) root' used (decide (ctx.typeCode.toNat = 2)) := by
    obtain ⟨tblk', htb', hmeta, _⟩ := heff.2.2.2.1 ctx.tb ctx.tblk ctx.htb_blk
      (Or.inl (mem_mutRanges_tb (lo := ctx.toff.toInt.toNat) (hi := ctx.toff.toInt.toNat)
        (Nat.le_refl _) (by omega)).1) id
    have hinB := inBounds_iff.mp ctx.htb_inB
    have hin' : Mem.inBounds tblk' ctx.toff (4 * used) = true :=
      inBounds_iff.mpr ⟨hinB.1, by rw [hmeta.1]; omega⟩
    have hal' : Mem.isAligned tblk' ctx.toff 2 = true := by
      simpa [Mem.isAligned, hmeta.2.2.2.2] using ctx.htb_al
    exact ⟨h1r, hr15, hpow, hu1732, ctx.tb, ctx.toff, tblk', rfl, htb', hin', hal', hslots⟩
  refine ⟨⟨rfl, hlib', 0, rfl, Or.inl rfl,
    ctx.typeCode, ctx.codesVal, .ptr ctx.lb ctx.loff, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff,
    ctx.cap, ctx.root0, rfl, rfl, rfl, rfl, ctx.htpb_rd, ctx.hbpb_rd, rfl, ctx.hcap_eq, hfp, hsp, hout,
    fun hne => False.elim (hne rfl),
    fun _ => ⟨newOff, root', used, htp, hbp, hnewOff, h1r,
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ctx.hr0_15; omega)]; exact hr0), hr15, hpow, hcap,
      fun h0 _ _ => hc0 h0, hc1, hc2, hctv⟩⟩,
    ctx.typeCode, .ptr ctx.lb ctx.loff, ctx.codesVal, .ptr ctx.tpb ctx.tpo,
    .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff,
    ctx.tpb, ctx.bpb, ctx.tb, ctx.wb, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, ctx.cap,
    rfl, rfl, ctx.htpb_rd, rfl, rfl, ctx.hcap_eq, heff⟩

end TableCtx

/-- Stack-allocated frame of `inflate_table` (`here`, `count[16]`, `offs[16]`). -/
structure TableFrame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os) where
  hereBid : BlockId
  countBid : BlockId
  offsBid : BlockId
  m_base : Mem
  hslot : StackSlotExt [offsBid, countBid, hereBid] m_init m_base
  hhere_ne_count : hereBid ≠ countBid
  hhere_ne_offs : hereBid ≠ offsBid
  hcount_ne_offs : countBid ≠ offsBid
  hhere_init : StructAt prog.tags m_base hereBid 0 codeCTySchema true FieldVals.empty
  hcount_init : ArraySlice prog.tags m_base countBid 0 (.int .u16) 16 true
  hoffs_init : ArraySlice prog.tags m_base offsBid 0 (.int .u16) 16 true

namespace TableFrame

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_init : Mem} {os : OSState}
  {ctx : TableCtx prog gEnv m0 os0 m_init os}

abbrev stkSet (fr : TableFrame ctx) : BlockId → Prop :=
  fun b => b = fr.hereBid ∨ b = fr.countBid ∨ b = fr.offsBid

abbrev eff (fr : TableFrame ctx) (m : Mem) : Prop :=
  LocalEffect fr.m_base m os os ctx.mutRanges fr.stkSet (fun _ => False) (fun _ => False)

theorem not_stk_of_init_some (fr : TableFrame ctx) {b : BlockId} {blk : Block}
    (hb : m_init.blocks b = some blk) : ¬ fr.stkSet b := by
  intro hm
  have hmem : b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with rfl | rfl | rfl <;> simp
  exact fr.hslot.not_mem_of_some hb hmem

theorem eff_refl (fr : TableFrame ctx) : fr.eff fr.m_base :=
  (LocalEffect.refl fr.m_base os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => False.elim h) (fun _ h => False.elim h)

theorem to_exit_eff (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    LocalEffect m_init (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os os
      ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False) :=
  freeStack_three_localEffect fr.hslot heff

theorem arraySlice_tb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.tb ctx.toff codeCTy ctx.cap true :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_tb_init.of_blocks_eq (fr.hslot.agree ctx.tb (fr.hslot.not_mem_of_some ctx.htb_blk)))

theorem arraySlice_wb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.wb ctx.woff (.int .u16) 288 true :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_wb_init.of_blocks_eq (fr.hslot.agree ctx.wb (fr.hslot.not_mem_of_some ctx.hwb_blk)))

theorem arraySlice_lb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false :=
  arraySlice_of_localEffect heff
    (ctx.arraySlice_lb_init.of_blocks_eq (fr.hslot.agree ctx.lb (fr.hslot.not_mem_of_some ctx.hlb_blk)))

theorem arraySlice_count (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m fr.countBid 0 (.int .u16) 16 true :=
  arraySlice_of_localEffect heff fr.hcount_init

theorem arraySlice_offs (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    ArraySlice prog.tags m fr.offsBid 0 (.int .u16) 16 true :=
  arraySlice_of_localEffect heff fr.hoffs_init

theorem typedCell_tpb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    TypedCell prog.tags m (.ptr ctx.tpb ctx.tpo) huffCodeCTy.ptr :=
  typedCell_of_localEffect heff (fr.hslot.typedCell ctx.htc_tpb)

theorem typedCell_bpb (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    TypedCell prog.tags m (.ptr ctx.bpb ctx.bpo) (.int .u32) :=
  typedCell_of_localEffect heff (fr.hslot.typedCell ctx.htc_bpb)

theorem read_lens (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat}
    (hi : i < ctx.codesVal.toNat) :
    Sem.readVal prog.tags m ctx.lb (Int64.ofInt (ctx.loff.toInt + 2 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (ctx.f i))) := by
  have hbase_lb : fr.m_base.blocks ctx.lb = some ctx.lblk := fr.hslot.blocks_eq_of_some ctx.hlb_blk
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hinB := inBounds_iff.mp ctx.hlb_inB
  have hszlt := ctx.lblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt = ctx.loff.toInt + 2 * (i : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hdisj : ∀ k, (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt.toNat ≤ k →
      k < (Int64.ofInt (ctx.loff.toInt + 2 * (i : Int))).toInt.toNat + sizeofTy prog.tags (.int .u16) →
      ¬ InMutRanges ctx.mutRanges ctx.lb k := by
    intro k hk1 hk2 ⟨r, hr, hrb, hlo, hhi⟩
    simp only [TableCtx.mutRanges, inflateTableMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hrb hlo hhi
    · rcases ctx.hdisj_lb_tp with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htpb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htpb_inB).1; omega
    · rcases ctx.hdisj_lb_bp with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.hbpb_inB).1; omega
      · have := (inBounds_iff.mp ctx.hbpb_inB).1; omega
    · rcases ctx.hdisj_lb_tb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
    · rcases ctx.hdisj_lb_wb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
      · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
  have heq := readVal_eq_of_localEffect_disj heff hbase_lb (fr.not_stk_of_init_some ctx.hlb_blk)
    (by omega) (by rw [hsz2]; omega) hdisj
  rw [heq, readVal_eq_of_blocks_eq prog.tags (fr.hslot.agree ctx.lb (fr.hslot.not_mem_of_some ctx.hlb_blk))]
  exact (ctx.f_spec hi).1

theorem blocks_eq_ro_static (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m)
    {b : BlockId} {blk : Block} (hm0 : m0.blocks b = some blk) (hro : blk.perm = .ro) (hsz : blk.size ≠ 4) :
    m.blocks b = some blk := by
  have hmi : m_init.blocks b = some blk := ctx.m_init_ro_static hm0 hsz
  have hmb : fr.m_base.blocks b = some blk := fr.hslot.blocks_eq_of_some hmi
  have hnt : ¬ TouchesBlock ctx.mutRanges b := by
    intro ht
    obtain ⟨blk', hb', hrw⟩ := ctx.mutRanges_rw b ht
    rw [hmi] at hb'; cases hb'; rw [hro] at hrw; cases hrw
  exact (heff.2.2.1 b (by simp [hmb]) hnt (fr.not_stk_of_init_some hmi) id).trans hmb

theorem read_lbase (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 31) :
    m.blocks ctx.b_lb = some ctx.blk_lb ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_lb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableLbaseVals[i]! ∧ bv.toNat ≤ 258 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_lb ctx.hro_lb (by rw [ctx.hsz_lb]; omega)
  obtain ⟨bv, hrd, h1, h2⟩ := ctx.hrd_lb i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_lb.symm)]; exact hrd, h1, h2⟩

theorem read_lext (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 31) :
    m.blocks ctx.b_le = some ctx.blk_le ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_le (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableLextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 199 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_le ctx.hro_le (by rw [ctx.hsz_le]; omega)
  obtain ⟨bv, hrd, h1, h2, h3⟩ := ctx.hrd_le i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_le.symm)]; exact hrd, h1, h2, h3⟩

theorem read_dbase (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 32) :
    m.blocks ctx.b_db = some ctx.blk_db ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_db (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableDbaseVals[i]! ∧ bv.toNat ≤ 24577 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_db ctx.hro_db (by rw [ctx.hsz_db]; omega)
  obtain ⟨bv, hrd, h1, h2⟩ := ctx.hrd_db i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_db.symm)]; exact hrd, h1, h2⟩

theorem read_dext (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) {i : Nat} (hi : i < 32) :
    m.blocks ctx.b_de = some ctx.blk_de ∧
    ∃ bv : BitVec 16,
      Sem.readVal prog.tags m ctx.b_de (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 bv) ∧
      bv = BitVec.ofInt 16 inflateTableDextVals[i]! ∧ 16 ≤ bv.toNat ∧ bv.toNat ≤ 64 := by
  have hb := fr.blocks_eq_ro_static heff ctx.hm0_de ctx.hro_de (by rw [ctx.hsz_de]; omega)
  obtain ⟨bv, hrd, h1, h2, h3⟩ := ctx.hrd_de i hi
  exact ⟨hb, bv, by rw [readVal_eq_of_blocks_eq prog.tags (hb.trans ctx.hm0_de.symm)]; exact hrd, h1, h2, h3⟩

end TableFrame

/-- Register payload for all 18 local register variables of `inflate_table`. -/
structure TableRegVals where
  v_len : Val := .undef
  v_sym : Val := .undef
  v_min : Val := .undef
  v_max : Val := .undef
  v_root : Val := .undef
  v_curr : Val := .undef
  v_drop : Val := .undef
  v_left : Val := .undef
  v_used : Val := .undef
  v_huff : Val := .undef
  v_incr : Val := .undef
  v_fill : Val := .undef
  v_low : Val := .undef
  v_mask : Val := .undef
  v_next : Val := .undef
  v_base : Val := .null
  v_extra : Val := .null
  v_match : Val := .int .u32 0

abbrev mkTableRegs (tc : BitVec 32) (lb : BlockId) (loff : Int64) (codesVal : BitVec 32)
    (tpb : BlockId) (tpo : Int64) (bpb : BlockId) (bpo : Int64) (wb : BlockId) (woff : Int64)
    (rv : TableRegVals) : RegEnv :=
  [("match", rv.v_match, .int .u32),
   ("extra", rv.v_extra, .ptr (.const_ (.int .u16))),
   ("base", rv.v_base, .ptr (.const_ (.int .u16))),
   ("next", rv.v_next, .ptr codeCTy),
   ("mask", rv.v_mask, .int .u32),
   ("low", rv.v_low, .int .u32),
   ("fill", rv.v_fill, .int .u32),
   ("incr", rv.v_incr, .int .u32),
   ("huff", rv.v_huff, .int .u32),
   ("used", rv.v_used, .int .u32),
   ("left", rv.v_left, .int .i32),
   ("drop", rv.v_drop, .int .u32),
   ("curr", rv.v_curr, .int .u32),
   ("root", rv.v_root, .int .u32),
   ("max", rv.v_max, .int .u32),
   ("min", rv.v_min, .int .u32),
   ("sym", rv.v_sym, .int .u32),
   ("len", rv.v_len, .int .u32),
   ("work", .ptr wb woff, .ptr (.int .u16)),
   ("bits", .ptr bpb bpo, .ptr (.int .u32)),
   ("table", .ptr tpb tpo, .ptr (.ptr codeCTy)),
   ("codes", .int .u32 codesVal, .int .u32),
   ("lens", .ptr lb loff, .ptr (.int .u16)),
   ("type", .int .u32 tc, codetypeTy)]

abbrev mkTableStack (hereBid countBid offsBid : BlockId) : Env :=
  [("offs", offsBid, .array (.int .u16) (some 16)),
   ("count", countBid, .array (.int .u16) (some 16)),
   ("here", hereBid, codeCTy)]


/-! ### 4.2 Loop Invariants, Measures, and Programmatic AST Annotation (`inflateTableAnn`) -/

def readU16At (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (i : Nat) (v : Nat) : Prop :=
  Sem.readVal tags m b (Int64.ofInt (off.toInt + 2 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 v))

def regNat (s : SymState) (name : String) : Nat :=
  match s.regs.lookup name with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def loop0Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (len : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_len := .int .u32 (BitVec.ofNat 32 len) } ∧
    len ≤ 16 ∧ n = 16 - len ∧
    MemMutRange s0.mem s1.mem countBid 0 32 ∧
    (∀ j < len, readU16At prog.tags s1.mem countBid 0 j 0)

def loop1Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (sym : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_sym := .int .u32 (BitVec.ofNat 32 sym) } ∧
    sym ≤ cv.toNat ∧ n = cv.toNat - sym ∧
    MemMutRange s0.mem s1.mem countBid 0 32 ∧
    (∀ l ≤ 15, readU16At prog.tags s1.mem countBid 0 l
      (cnt (lenFn prog.tags s0.mem lb loff cv.toNat) sym l))

def loop2Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (mx : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_max := .int .u32 (BitVec.ofNat 32 mx) } ∧
    mx ≤ 15 ∧ n = mx ∧
    (∀ l, mx < l → l ≤ 15 → cnt (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l = 0)

def loop3Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (mn mx : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    rv0.v_max = .int .u32 (BitVec.ofNat 32 mx) ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_min := .int .u32 (BitVec.ofNat 32 mn) } ∧
    1 ≤ mn ∧ mn ≤ mx ∧ mx ≤ 15 ∧ n = mx - mn ∧
    (∀ l, 1 ≤ l → l < mn → cnt (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l = 0)

def loop4Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (rv0 : TableRegVals) (len : Nat) (leftVal : Int),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with
        v_len := .int .u32 (BitVec.ofNat 32 len),
        v_left := .int .i32 (BitVec.ofInt 32 leftVal) } ∧
    1 ≤ len ∧ len ≤ 16 ∧ n = 16 - len ∧
    0 ≤ leftVal ∧
    leftVal = (2 ^ (len - 1) : Int) - (Kc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat (len - 1) : Int) ∧
    (∀ l, 1 ≤ l → l < len → Kc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat l ≤ 2 ^ l)

def loop5Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (len : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_len := .int .u32 (BitVec.ofNat 32 len) } ∧
    1 ≤ len ∧ len ≤ 15 ∧ n = 15 - len ∧
    MemMutRange s0.mem s1.mem offsBid 0 32 ∧
    (∀ l, 1 ≤ l → l ≤ len →
      readU16At prog.tags s1.mem offsBid 0 l
        (Tc (lenFn prog.tags s0.mem lb loff cv.toNat) cv.toNat (l - 1)))

def loop6Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (tc cv : BitVec 32) (lb tpb bpb wb : BlockId) (loff tpo bpo woff : Int64)
    (hereBid countBid offsBid : BlockId) (rv0 : TableRegVals) (sym : Nat),
    s0.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv0 ∧
    s0.stack = mkTableStack hereBid countBid offsBid ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧
    s1.regs = mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff
      { rv0 with v_sym := .int .u32 (BitVec.ofNat 32 sym) } ∧
    sym ≤ cv.toNat ∧ n = cv.toNat - sym ∧
    LocalEffect s0.mem s1.mem s0.os s0.os
      [(wb, woff.toInt.toNat, woff.toInt.toNat + 2 * 288)]
      (fun b => b = offsBid) (fun _ => False) (fun _ => False) ∧
    (let f := lenFn prog.tags s0.mem lb loff cv.toNat
     (∀ l, 1 ≤ l → l ≤ 15 →
       readU16At prog.tags s1.mem offsBid 0 l (Tc f cv.toNat (l - 1) + cnt f sym l)) ∧
     (∀ l, 1 ≤ l → l ≤ 15 → ∀ j (hj : j < cnt f sym l),
       readU16At prog.tags s1.mem wb woff (Tc f cv.toNat (l - 1) + j) ((fl f l sym)[j]'hj)))

structure Loop7Wit where
  tc : BitVec 32
  cv : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  tb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  toff : Int64
  woff : Int64
  hereBid : BlockId
  countBid : BlockId
  offsBid : BlockId
  rv0 : TableRegVals
  root : Nat
  minV : Nat
  maxV : Nat
  matchV : Nat
  maskV : Nat
  sym : Nat
  len : Nat
  curr : Nat
  drop : Nat
  used : Nat
  huff : Nat
  low : Nat
  nextOff : Nat
  subtables : Nat
  grpStart : Nat
  leftV : Val
  incrV : Val
  fillV : Val

def loop7InvCore (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) (w : Loop7Wit) : Prop :=
  s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
  s0.stack = mkTableStack w.hereBid w.countBid w.offsBid ∧
  w.rv0.v_root = .int .u32 (BitVec.ofNat 32 w.root) ∧
  w.rv0.v_max = .int .u32 (BitVec.ofNat 32 w.maxV) ∧
  w.rv0.v_match = .int .u32 (BitVec.ofNat 32 w.matchV) ∧
  w.rv0.v_mask = .int .u32 (BitVec.ofNat 32 w.maskV) ∧
  w.rv0.v_next = .ptr w.tb w.toff ∧
  w.root ≤ 15 ∧ w.maxV ≤ 15 ∧ w.matchV < 2 ^ 32 ∧ w.maskV < 2 ^ 32 ∧
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
    { w.rv0 with
      v_sym := .int .u32 (BitVec.ofNat 32 w.sym),
      v_len := .int .u32 (BitVec.ofNat 32 w.len),
      v_min := .int .u32 (BitVec.ofNat 32 w.minV),
      v_curr := .int .u32 (BitVec.ofNat 32 w.curr),
      v_drop := .int .u32 (BitVec.ofNat 32 w.drop),
      v_left := w.leftV,
      v_used := .int .u32 (BitVec.ofNat 32 w.used),
      v_huff := .int .u32 (BitVec.ofNat 32 w.huff),
      v_incr := w.incrV,
      v_fill := w.fillV,
      v_low := .int .u32 (BitVec.ofNat 32 w.low),
      v_next := .ptr w.tb (Int64.ofInt (w.toff.toInt + 4 * w.nextOff)) } ∧
  (let f := lenFn prog.tags s0.mem w.lb w.loff w.cv.toNat
   let T := Tc f w.cv.toNat 15
   w.sym < T ∧ n = 288 - w.sym ∧
   w.len = lenAt f w.cv.toNat w.sym ∧
   w.huff = rev w.len (val f w.cv.toNat w.sym) ∧
   1 ≤ w.curr ∧ w.drop + w.curr ≤ w.maxV ∧ w.len ≤ w.drop + w.curr ∧
   w.nextOff + 2 ^ w.curr = w.used ∧ 2 ^ w.root ≤ w.used ∧
   (w.tc.toNat = 0 → w.used ≤ 128 ∧ w.used ≤ 2 ^ w.root + w.subtables * 2 ^ (w.maxV - w.root) ∧
     (w.drop = 0 → w.subtables = 0) ∧
     (w.drop = w.root → 1 ≤ w.subtables ∧ 2 * (w.subtables - 1) ≤ w.grpStart ∧
       w.grpStart ≤ w.sym ∧ w.grpStart + 1 < T ∧
       pre f w.cv.toNat w.root (w.grpStart + 1) = pre f w.cv.toNat w.root w.grpStart ∧
       pre f w.cv.toNat w.root w.sym = pre f w.cv.toNat w.root w.grpStart)) ∧
   (w.tc.toNat = 1 → w.used ≤ 1332) ∧
   (w.tc.toNat = 2 → w.used ≤ 400) ∧
   ((w.drop = 0 ∧ w.nextOff = 0 ∧ w.curr = w.root ∧ w.low = 2 ^ 32 - 1 ∧ w.len ≤ w.root ∧ w.used = 2 ^ w.root) ∨
    (w.drop = w.root ∧ 2 ^ w.root ≤ w.nextOff ∧ w.root < w.len ∧
     w.low = w.huff % 2 ^ w.root ∧ w.low = rev w.root (pre f w.cv.toNat w.root w.sym) ∧
     w.curr = currOf f w.cv.toNat w.root w.grpStart ∧ w.grpStart ≤ w.sym ∧
     pre f w.cv.toNat w.root w.sym = pre f w.cv.toNat w.root w.grpStart ∧
     w.root < lenAt f w.cv.toNat w.grpStart ∧
     val f w.cv.toNat w.grpStart % 2 ^ (lenAt f w.cv.toNat w.grpStart - w.root) = 0)) ∧
   LocalEffect s0.mem s1.mem s0.os s0.os
     [(w.tb, w.toff.toInt.toNat, w.toff.toInt.toNat + 4 * w.used)]
     (fun b => b = w.hereBid ∨ b = w.countBid) (fun _ => False) (fun _ => False) ∧
   (∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags s1.mem w.countBid 0 l (rem f w.cv.toNat w.sym l)) ∧
   (∃ hereVals, StructAt prog.tags s1.mem w.hereBid 0 codeCTySchema true hereVals) ∧
   (Complete f w.cv.toNat →
     (∀ idx < 2 ^ w.root,
       (rev w.root idx * 2 ^ (15 - w.root) < canK f w.cv.toNat w.sym ∨ (w.drop = w.root ∧ idx = w.low)) →
       SlotValid prog.tags s1.mem w.tb w.toff w.root w.used (decide (w.tc.toNat = 2)) idx) ∧
     (∀ idx, 2 ^ w.root ≤ idx → idx < w.nextOff →
       SlotValid prog.tags s1.mem w.tb w.toff w.root w.used (decide (w.tc.toNat = 2)) idx) ∧
     (w.drop = w.root → ∀ offset < 2 ^ w.curr,
       (pre f w.cv.toNat w.root w.sym * 2 ^ w.curr + rev w.curr offset) * 2 ^ (15 - (w.root + w.curr)) < canK f w.cv.toNat w.sym →
       SlotValid prog.tags s1.mem w.tb w.toff w.root w.used (decide (w.tc.toNat = 2)) (w.nextOff + offset))))

def loop7Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop7Wit, loop7InvCore prog s0 n s1 w

structure Loop8Wit where
  tc : BitVec 32
  cv : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  tb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  toff : Int64
  woff : Int64
  hereBid : BlockId
  countBid : BlockId
  offsBid : BlockId
  rv0 : TableRegVals
  nextOff : Nat
  huff : Nat
  drop : Nat
  incr : Nat
  curr : Nat
  fill : Nat
  op : Nat
  bits : Nat
  val : Nat

def loop8InvCore (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) (w : Loop8Wit) : Prop :=
  s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
  s0.stack = mkTableStack w.hereBid w.countBid w.offsBid ∧
  w.rv0.v_next = .ptr w.tb (Int64.ofInt (w.toff.toInt + 4 * w.nextOff)) ∧
  w.rv0.v_huff = .int .u32 (BitVec.ofNat 32 w.huff) ∧
  w.rv0.v_drop = .int .u32 (BitVec.ofNat 32 w.drop) ∧
  w.rv0.v_incr = .int .u32 (BitVec.ofNat 32 w.incr) ∧
  w.rv0.v_curr = .int .u32 (BitVec.ofNat 32 w.curr) ∧
  w.rv0.v_fill = .int .u32 (BitVec.ofNat 32 (2 ^ w.curr)) ∧
  w.nextOff < 2 ^ 16 ∧ w.huff < 2 ^ 16 ∧ w.drop ≤ 15 ∧ w.incr ≤ 2 ^ 15 ∧ w.curr ≤ 15 ∧
  w.op < 256 ∧ w.bits < 256 ∧ w.val < 65536 ∧
  Sem.readVal prog.tags s0.mem w.tpb w.tpo huffCodeCTy.ptr = some (.ptr w.tb w.toff) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 w.op)) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 1 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 w.bits)) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 2 (.int .u16) = some (.int .u16 (BitVec.ofNat 16 w.val)) ∧
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
    { w.rv0 with v_fill := .int .u32 (BitVec.ofNat 32 w.fill) } ∧
  0 < w.incr ∧ w.incr ∣ 2 ^ w.curr ∧ w.incr ∣ w.fill ∧ 0 < w.fill ∧ w.fill ≤ 2 ^ w.curr ∧ n = w.fill ∧
  MemMutRange s0.mem s1.mem w.tb
    (w.toff.toInt.toNat + 4 * w.nextOff) (w.toff.toInt.toNat + 4 * (w.nextOff + 2 ^ w.curr)) ∧
  (∀ m, w.fill ≤ m * w.incr → m * w.incr < 2 ^ w.curr →
    let idx := w.nextOff + ((w.huff >>> w.drop) + m * w.incr)
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 w.op)) ∧
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx + 1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 w.bits)) ∧
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 w.val))) ∧
  (∀ idx root' used' isDist, idx < w.nextOff + 2 ^ w.curr →
    (∀ m, w.fill ≤ m * w.incr → m * w.incr < 2 ^ w.curr → idx ≠ w.nextOff + ((w.huff >>> w.drop) + m * w.incr)) →
    SlotValid prog.tags s0.mem w.tb w.toff root' used' isDist idx →
    SlotValid prog.tags s1.mem w.tb w.toff root' used' isDist idx)

def loop8Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop8Wit, loop8InvCore prog s0 n s1 w

structure Loop9Wit where
  tc : BitVec 32
  cv : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  woff : Int64
  rv0 : TableRegVals
  huff : Nat
  e : Nat
  incrVal : Nat

def loop9Inv (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop9Wit,
    s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
    w.rv0.v_huff = .int .u32 (BitVec.ofNat 32 w.huff) ∧
    w.huff < 2 ^ 16 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
      { w.rv0 with v_incr := .int .u32 (BitVec.ofNat 32 w.incrVal) } ∧
    n = w.incrVal ∧
    ((w.e ≤ 14 ∧ w.incrVal = 2 ^ w.e ∧ incrLoop w.huff w.e = incrLoop w.huff (regNat s0 "len" - 1)) ∨
     (w.incrVal = 0 ∧ incrLoop w.huff (regNat s0 "len" - 1) = 0))

structure Loop10Wit where
  tc : BitVec 32
  cv : BitVec 32
  lb : BlockId
  tpb : BlockId
  bpb : BlockId
  wb : BlockId
  loff : Int64
  tpo : Int64
  bpo : Int64
  woff : Int64
  hereBid : BlockId
  countBid : BlockId
  offsBid : BlockId
  rv0 : TableRegVals
  mx : Nat
  drop : Nat
  curr : Nat
  symNext : Nat
  leftVal : Int

def loop10Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop10Wit,
    s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
    s0.stack = mkTableStack w.hereBid w.countBid w.offsBid ∧
    w.rv0.v_max = .int .u32 (BitVec.ofNat 32 w.mx) ∧
    w.rv0.v_drop = .int .u32 (BitVec.ofNat 32 w.drop) ∧
    w.rv0.v_sym = .int .u32 (BitVec.ofNat 32 w.symNext) ∧
    w.symNext < 2 ^ 16 ∧
    s1.os = s0.os ∧ s1.stack = s0.stack ∧ s1.mem = s0.mem ∧
    s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
      { w.rv0 with
        v_curr := .int .u32 (BitVec.ofNat 32 w.curr),
        v_left := .int .i32 (BitVec.ofInt 32 w.leftVal) } ∧
    1 ≤ w.curr ∧ w.curr + w.drop ≤ w.mx ∧ w.mx ≤ 15 ∧ n = w.mx - (w.curr + w.drop) ∧
    0 < w.leftVal ∧ w.leftVal ≤ 2 ^ w.curr ∧
    SL (rem (lenFn prog.tags s0.mem w.lb w.loff w.cv.toNat) w.cv.toNat w.symNext) w.drop w.mx w.curr w.leftVal =
      SL (rem (lenFn prog.tags s0.mem w.lb w.loff w.cv.toNat) w.cv.toNat w.symNext) w.drop w.mx
        (regNat s0 "curr") (2 ^ (regNat s0 "curr") : Nat)

noncomputable def inflateTableAnnCfg (prog : Prog) : AnnConfig where
  stkVars := ["here", "count", "offs"]
  loops := fun
    | 0 => some ⟨loop0Inv prog, fun s => 16 - regNat s "len"⟩
    | 1 => some ⟨loop1Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 2 => some ⟨loop2Inv prog, fun s => regNat s "max"⟩
    | 3 => some ⟨loop3Inv prog, fun s => regNat s "max" - regNat s "min"⟩
    | 4 => some ⟨loop4Inv prog, fun s => 16 - regNat s "len"⟩
    | 5 => some ⟨loop5Inv prog, fun s => 15 - regNat s "len"⟩
    | 6 => some ⟨loop6Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 7 => some ⟨loop7Inv prog, fun s => 288 - regNat s "sym"⟩
    | 8 => some ⟨loop8Inv prog, fun s => regNat s "fill"⟩
    | 9 => some ⟨loop9Inv, fun s => regNat s "incr"⟩
    | 10 => some ⟨loop10Inv prog, fun s => regNat s "max" - (regNat s "curr" + regNat s "drop")⟩
    | _ => none

noncomputable def inflateTableAnn (prog : Prog) : AnnStmt :=
  annotateCStmt (inflateTableAnnCfg prog) inftreesTU_fn_inflate_table.body

theorem inflateTableAnn_erase (prog : Prog) :
    (inflateTableAnn prog).erase = inftreesTU_fn_inflate_table.body :=
  erase_annotateCStmt (inflateTableAnnCfg prog) inftreesTU_fn_inflate_table.body

noncomputable def inflateTableBodyList (prog : Prog) : List AnnStmt :=
  match inftreesTU_fn_inflate_table.body with
  | .block ss => (annotateCStmtListAux (inflateTableAnnCfg prog) 0 0 ss).1
  | _ => []

theorem inflateTableAnn_eq_block (prog : Prog) :
    inflateTableAnn prog = .block (inflateTableBodyList prog) := rfl

theorem annHasLabelList_take {lbl : String} :
    ∀ (n : Nat) (ss : List AnnStmt),
      AnnStmt.annHasLabelList lbl ss = false → AnnStmt.annHasLabelList lbl (ss.take n) = false
  | 0, _, _ => rfl
  | _, [], _ => by simp [AnnStmt.annHasLabelList]
  | n + 1, hd :: tl, h => by
    simp only [List.take_succ_cons, AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, annHasLabelList_take n tl h.2⟩

theorem annHasLabelList_drop {lbl : String} :
    ∀ (n : Nat) (ss : List AnnStmt),
      AnnStmt.annHasLabelList lbl ss = false → AnnStmt.annHasLabelList lbl (ss.drop n) = false
  | 0, _, h => h
  | _, [], _ => by simp [AnnStmt.annHasLabelList]
  | n + 1, _ :: tl, h => by
    simp only [List.drop_succ_cons]
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h
    exact annHasLabelList_drop n tl h.2

mutual
def cstmtHasLabelList (lbl : String) : List CStmt → Bool
  | [] => false
  | hd :: tl => cstmtHasLabel lbl hd || cstmtHasLabelList lbl tl

def cstmtHasLabel (lbl : String) : CStmt → Bool
  | .labelStmt l body => l == lbl || cstmtHasLabel lbl body
  | .block ss => cstmtHasLabelList lbl ss
  | .ifStmt _ t f? =>
    cstmtHasLabel lbl t || match f? with | none => false | some f => cstmtHasLabel lbl f
  | .whileStmt _ body | .doWhileStmt body _ | .forStmt _ _ _ body
  | .switchStmt _ body | .caseStmt _ body | .defaultStmt body => cstmtHasLabel lbl body
  | _ => false
end

mutual
theorem annHasLabel_eq_cstmtHasLabel_erase (lbl : String) :
    ∀ s : AnnStmt, AnnStmt.annHasLabel lbl s = cstmtHasLabel lbl s.erase
  | .nop | .fallthrough | .asmStmt _ _ _ _ | .expr _ | .decl _ | .decls _ | .stackDecl _ | .stackDecls _ | .mixedDecls _
  | .gotoStmt _ | .breakStmt | .continueStmt | .returnStmt _ => rfl
  | .labelStmt l body => by
    change (l == lbl || AnnStmt.annHasLabel lbl body) = (l == lbl || cstmtHasLabel lbl body.erase)
    rw [annHasLabel_eq_cstmtHasLabel_erase lbl body]
  | .block ss => annHasLabelList_eq_cstmtHasLabelList_erase lbl ss
  | .ifStmt _ t none | .ifJoin _ t none _ => by
    change (AnnStmt.annHasLabel lbl t || false) = (cstmtHasLabel lbl t.erase || false)
    rw [annHasLabel_eq_cstmtHasLabel_erase lbl t]
  | .ifStmt _ t (some f) | .ifJoin _ t (some f) _ => by
    change (AnnStmt.annHasLabel lbl t || AnnStmt.annHasLabel lbl f) =
      (cstmtHasLabel lbl t.erase || cstmtHasLabel lbl f.erase)
    rw [annHasLabel_eq_cstmtHasLabel_erase lbl t, annHasLabel_eq_cstmtHasLabel_erase lbl f]
  | .whileLoop _ body _ _ | .doWhileLoop body _ _ _ | .doWhileGotos body _ _ _ _
  | .forLoop _ _ _ body _ _ | .switchStmt _ body | .caseStmt _ body | .defaultStmt body =>
    annHasLabel_eq_cstmtHasLabel_erase lbl body

theorem annHasLabelList_eq_cstmtHasLabelList_erase (lbl : String) :
    ∀ ss : List AnnStmt, AnnStmt.annHasLabelList lbl ss = cstmtHasLabelList lbl (AnnStmt.eraseList ss)
  | [] => rfl
  | hd :: tl => by
    change (AnnStmt.annHasLabel lbl hd || AnnStmt.annHasLabelList lbl tl) =
      (cstmtHasLabel lbl hd.erase || cstmtHasLabelList lbl (AnnStmt.eraseList tl))
    rw [annHasLabel_eq_cstmtHasLabel_erase lbl hd, annHasLabelList_eq_cstmtHasLabelList_erase lbl tl]
end

theorem annHasLabel_inflateTableBody (prog : Prog) (lbl : String) :
    AnnStmt.annHasLabelList lbl (inflateTableBodyList prog) = false := by
  have h1 := annHasLabel_eq_cstmtHasLabel_erase lbl (inflateTableAnn prog)
  rw [inflateTableAnn_erase] at h1
  rw [inflateTableAnn_eq_block] at h1
  exact h1.trans rfl

theorem lenFn_eq_of_read_eq {tags : TypeEnv} {m1 m2 : Mem} {lb : BlockId} {loff : Int64}
    {codes : Nat}
    (h : ∀ i < codes,
      Sem.readVal tags m2 lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16) =
      Sem.readVal tags m1 lb (Int64.ofInt (loff.toInt + 2 * i)) (.int .u16)) :
    lenFn tags m2 lb loff codes = lenFn tags m1 lb loff codes := by
  funext i
  unfold lenFn
  by_cases hi : i < codes
  · simp only [hi, ↓reduceIte, h i hi]
  · simp only [hi, ↓reduceIte]

theorem evalPtrAdd_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off (.int .u16) count reqRW) (hle : idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) (.int .u16) idx =
      some (.ptr b (Int64.ofInt (off.toInt + 2 * idx))) := by
  have h1 := ha.evalPtrAdd_nat (cfg := cfg) (el := .int .u16) rfl hle
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  rw [hsz2] at h1
  simpa [Int.mul_comm] using h1

theorem evalPtrAdd_codeCTy {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off codeCTy count reqRW) (hle : idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) codeCTy idx =
      some (.ptr b (Int64.ofInt (off.toInt + 4 * idx))) := by
  have h1 := ha.evalPtrAdd_nat (cfg := cfg) (el := codeCTy) rfl hle
  rw [sizeofTy_codeCTy] at h1
  simpa [Int.mul_comm] using h1

theorem evalPtrAdd_codeCTy_from {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count start idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off codeCTy count reqRW) (hsum : start + idx ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofInt (off.toInt + 4 * start))) codeCTy idx =
      some (.ptr b (Int64.ofInt (off.toInt + 4 * (start + idx)))) := by
  have hsub := ha.subslice (show start ≤ count by omega)
  rw [sizeofTy_codeCTy] at hsub
  have hsub' : ArraySlice tags m b (Int64.ofInt (off.toInt + 4 * start)) codeCTy (count - start) reqRW := by
    simpa [Int.mul_comm] using hsub
  have hadd := evalPtrAdd_codeCTy (cfg := cfg) hsub' (show idx ≤ count - start by omega)
  rcases ha.blkProps with ⟨blk, _, _, hin, _⟩
  have hinB := inBounds_iff.mp hin
  rw [sizeofTy_codeCTy] at hinB
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (off.toInt + 4 * (start : Int))).toInt = off.toInt + 4 * (start : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [ho] at hadd
  have hEq : off.toInt + 4 * (start : Int) + 4 * (idx : Int) = off.toInt + 4 * ((start + idx : Nat) : Int) := by
    omega
  rwa [hEq] at hadd

theorem evalPtrAdd_const_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {idx : Nat}
    (hb : m.blocks b = some blk) (hsz : 2 * idx ≤ blk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr b 0) (.const_ (.int .u16)) idx =
      some (.ptr b (Int64.ofNat (2 * idx))) := by
  have hsz2 : sizeofTy tags (.const_ (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; change sizeofTy tags (.int .u16) = 2; rw [sizeofTy_int]; rfl
  have hmax : (max 1 (sizeofTy tags (.const_ (.int .u16))) : Int) = 2 := by rw [hsz2]; rfl
  by_cases hkz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
  · have hidx0 : idx = 0 := by simp at hkz; exact hkz.1
    have haa : cfg.allowAddZeroAny = true := by simp at hkz; exact hkz.2
    subst hidx0
    simp [Sem.evalPtrAdd, haa]
  · have hkz_f : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hmax, bind, Option.bind, guard, Pure.pure]
    have h0 : (0 : Int) ≤ (0 : Int64).toInt + (idx : Int) * 2 := by change (0 : Int) ≤ 0 + _; omega
    have h1 : (0 : Int64).toInt + (idx : Int) * 2 ≤ (blk.size : Int) := by change 0 + _ ≤ _; omega
    simp only [h0, h1, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq, Val.ptr.injEq, true_and]
    change Int64.ofInt (0 + (idx : Int) * 2) = Int64.ofInt ((2 * idx : Nat) : Int)
    congr 1; omega

theorem readVal_u16_of_const_u16 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} :
    Sem.readVal tags m b off (.const_ (.int .u16)) = Sem.readVal tags m b off (.int .u16) := by
  unfold Sem.readVal; rfl

theorem valAsInt_u32 (n : Nat) (hn : n < 2 ^ 32) :
    Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 n)) = some (.u32, (n : Int)) := by
  unfold Sem.valAsInt?
  have hs : IntKind.u32.signed = false := rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
    Nat.mod_eq_of_lt hn]

theorem int_bmod_pow32 {z : Int} (h1 : -(2 ^ 31 : Int) ≤ z) (h2 : z < 2 ^ 31) :
    z.bmod (2 ^ 32) = z :=
  Int.bmod_eq_of_le (by omega) (by omega)

theorem valAsInt_i32 (z : Int) (h1 : -(2 ^ 31 : Int) ≤ z) (h2 : z < 2 ^ 31) :
    Sem.valAsInt? (.int .i32 (BitVec.ofInt 32 z)) = some (.i32, z) := by
  unfold Sem.valAsInt?
  have hs : IntKind.i32.signed = true := rfl
  simp only [hs, ↓reduceIte, BitVec.toInt_ofInt, IntKind.bits, int_bmod_pow32 h1 h2]

theorem readVal_tpb_of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem}
    {tpb b2 : BlockId} {tpo : Int64} {lo hi : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : tpb ≠ b2) :
    Sem.readVal tags m2 tpb tpo huffCodeCTy.ptr = Sem.readVal tags m1 tpb tpo huffCodeCTy.ptr :=
  readVal_eq_of_blocks_eq tags (hmut.2.1 tpb hne) tpo _

theorem readVal_bpb_of_memMut_ne {tags : TypeEnv} {m1 m2 : Mem}
    {bpb b2 : BlockId} {bpo : Int64} {lo hi : Nat}
    (hmut : MemMutRange m1 m2 b2 lo hi) (hne : bpb ≠ b2) :
    Sem.readVal tags m2 bpb bpo (.int .u32) = Sem.readVal tags m1 bpb bpo (.int .u32) :=
  readVal_eq_of_blocks_eq tags (hmut.2.1 bpb hne) bpo _


/-! ### 4.2b Shared Register/Stack Injection, Code-Entry, and Arithmetic Helpers -/

theorem mkTableRegs_inj
    {tc1 tc2 cv1 cv2 : BitVec 32} {lb1 lb2 tpb1 tpb2 bpb1 bpb2 wb1 wb2 : BlockId}
    {loff1 loff2 tpo1 tpo2 bpo1 bpo2 woff1 woff2 : Int64} {rv1 rv2 : TableRegVals}
    (h : mkTableRegs tc1 lb1 loff1 cv1 tpb1 tpo1 bpb1 bpo1 wb1 woff1 rv1 =
         mkTableRegs tc2 lb2 loff2 cv2 tpb2 tpo2 bpb2 bpo2 wb2 woff2 rv2) :
    tc1 = tc2 ∧ cv1 = cv2 ∧ lb1 = lb2 ∧ loff1 = loff2 ∧
    tpb1 = tpb2 ∧ tpo1 = tpo2 ∧ bpb1 = bpb2 ∧ bpo1 = bpo2 ∧
    wb1 = wb2 ∧ woff1 = woff2 ∧ rv1 = rv2 := by
  cases rv1; cases rv2
  dsimp only [mkTableRegs] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mkTableStack_inj {h1 h2 c1 c2 o1 o2 : BlockId}
    (h : mkTableStack h1 c1 o1 = mkTableStack h2 c2 o2) :
    h1 = h2 ∧ c1 = c2 ∧ o1 = o2 := by
  dsimp only [mkTableStack] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem valAsInt_u16 (n : Nat) (hn : n < 2 ^ 16) :
    Sem.valAsInt? (.int .u16 (BitVec.ofNat 16 n)) = some (.u16, (n : Int)) := by
  unfold Sem.valAsInt?
  have hs : IntKind.u16.signed = false := rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
    Nat.mod_eq_of_lt hn]

theorem bv32_ofNat_add_one {n : Nat} (_hn : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 n + BitVec.ofInt 32 1 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  omega

theorem bv32_ofNat_sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.ofInt 32 (-1)).toNat = 4294967295 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1]
  omega

theorem bv16_ofInt_i32_toInt {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.ofInt IntKind.u16.bits (BitVec.ofInt 32 (n : Int)).toInt = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toInt_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat, IntKind.bits,
    int_bmod_pow32 (z := (n : Int)) (by omega) (by omega)]
  have hmod : (n : Int) % ((2 ^ 16 : Nat) : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; omega

theorem evalPtrDiff_codeCTy {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {cap idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off codeCTy cap reqRW) (hidx : idx ≤ cap) :
    Sem.evalPtrDiff cfg tags m (.ptr b (Int64.ofInt (off.toInt + 4 * idx))) (.ptr b off) codeCTy =
      some (.int .i64 (BitVec.ofInt 64 idx)) := by
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  rw [sizeofTy_codeCTy] at hin
  have hinB := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (off.toInt + 4 * (idx : Int))).toInt = off.toInt + 4 * (idx : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, sizeofTy_codeCTy, ho, bind, Option.bind]
  have hc1 : (0 : Int) ≤ off.toInt + 4 * (idx : Int) := by omega
  have hc2 : off.toInt + 4 * (idx : Int) ≤ (blk.size : Int) := by omega
  have hc3 : (0 : Int) ≤ off.toInt := by omega
  have hc4 : off.toInt ≤ (blk.size : Int) := by omega
  have hmax : max (1 : Int) ((4 : Nat) : Int) = 4 := by decide
  have hdiff : off.toInt + 4 * (idx : Int) - off.toInt = 4 * (idx : Int) := by omega
  have hmod : (4 * (idx : Int)) % 4 = 0 := by omega
  have hdiv : (4 * (idx : Int)) / 4 = (idx : Int) := by omega
  have hs64 : IntKind.i64.signed = true := rfl
  have hb64 : IntKind.i64.bits = 64 := rfl
  have hinr : IntKind.i64.inRange (idx : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    simp only [hs64, hb64, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc1, hc2, hc3, hc4, decide_true, Bool.and_self, guard_true, hmax, hdiff, hmod, hdiv,
    beq_self_eq_true, Sem.ofIntExact, hs64, hinr, ↓reduceIte]
  rfl

theorem arraySlice_write_code_u8 {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {cap idx foff : Nat} (htbl : ArraySlice tags m tb toff codeCTy cap true)
    (hidx : idx < cap) (hfoff : foff = 0 ∨ foff = 1) (v : BitVec 8) :
    ∃ m',
      Sem.writeVal m tb (Int64.ofInt (toff.toInt + 4 * idx + foff)) (.int .u8) (.int .u8 v) = some m' ∧
      ArraySlice tags m' tb toff codeCTy cap true ∧
      MemMutRange m m' tb (toff.toInt.toNat + 4 * idx + foff) (toff.toInt.toNat + 4 * idx + foff + 1) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + foff)) (.int .u8) = some (.int .u8 v) := by
  rcases htbl.blkProps with ⟨tblk, htb, hrw, hin, hal⟩
  rw [sizeofTy_codeCTy] at hin; rw [alignofTy_codeCTy] at hal
  have hperm := hrw rfl
  have hinB := inBounds_iff.mp hin
  have hszlt := tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + (foff : Int))).toInt =
      toff.toInt + 4 * (idx : Int) + (foff : Int) := int64_ofInt_toInt (by omega) (by omega)
  have hin1 : Mem.inBounds tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int) + (foff : Int)))
      (sizeofTy tags (.int .u8)) = true := by
    rw [sizeofTy_int, inBounds_iff]; exact ⟨by omega, by change _ + 1 ≤ _; omega⟩
  have hal1 : Mem.isAligned tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int) + (foff : Int)))
      (alignofTy tags (.int .u8)) = true := by
    rw [alignofTy_int]; exact isAligned_one (by omega)
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .int .u8) rfl htb hperm hin1 hal1 ⟨v, rfl⟩
  have hsz1 : sizeofTy tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hblk' := writeBytes_blocks_eq htb hwb
  have hmut : MemMutRange m m' tb (toff.toInt.toNat + 4 * idx + foff)
      (toff.toInt.toNat + 4 * idx + foff + 1) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (by rw [ho]; omega) (Nat.le_refl _)
      (by rw [hbs_len, hsz1]; omega)
      (fun blk0 hb0 => by rw [htb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl tblk, fun _ => rfl⟩⟩)
  have htbl' : ArraySlice tags m' tb toff codeCTy cap true := by
    refine ⟨htbl.elemSzPos, htbl.elemAlPos, htbl.elemAlDvd, ⟨_, hblk', fun _ => hperm, ?_, ?_⟩⟩
    · rw [sizeofTy_codeCTy]; exact hin
    · rw [alignofTy_codeCTy]; exact hal
  exact ⟨m', hwr, htbl', hmut, hrd⟩

theorem arraySlice_write_code_u16 {tags : TypeEnv} {m : Mem} {tb : BlockId} {toff : Int64}
    {cap idx : Nat} (htbl : ArraySlice tags m tb toff codeCTy cap true)
    (hidx : idx < cap) (v : BitVec 16) :
    ∃ m',
      Sem.writeVal m tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) (.int .u16 v) = some m' ∧
      ArraySlice tags m' tb toff codeCTy cap true ∧
      MemMutRange m m' tb (toff.toInt.toNat + 4 * idx + 2) (toff.toInt.toNat + 4 * idx + 4) ∧
      Sem.readVal tags m' tb (Int64.ofInt (toff.toInt + 4 * idx + 2)) (.int .u16) = some (.int .u16 v) := by
  rcases htbl.blkProps with ⟨tblk, htb, hrw, hin, hal⟩
  rw [sizeofTy_codeCTy] at hin; rw [alignofTy_codeCTy] at hal
  have hperm := hrw rfl
  have hinB := inBounds_iff.mp hin
  have hszlt := tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt =
      toff.toInt + 4 * (idx : Int) + 2 := int64_ofInt_toInt (by omega) (by omega)
  have hin2 : Mem.inBounds tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2))
      (sizeofTy tags (.int .u16)) = true := by
    rw [sizeofTy_int, inBounds_iff]; exact ⟨by omega, by change _ + 2 ≤ _; omega⟩
  have hal2 : Mem.isAligned tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2))
      (alignofTy tags (.int .u16)) = true := by
    rw [alignofTy_int, isAligned_iff]; rw [isAligned_iff] at hal
    refine ⟨by omega, by decide, ?_⟩
    change (tblk.baseAddr.toNat + (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt.toNat) % 2 = 0
    have hnat : (Int64.ofInt (toff.toInt + 4 * (idx : Int) + 2)).toInt.toNat = toff.toInt.toNat + 4 * idx + 2 := by omega
    rw [hnat]; omega
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some (tags := tags) (ty := .int .u16) rfl htb hperm hin2 hal2 ⟨v, rfl⟩
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hblk' := writeBytes_blocks_eq htb hwb
  have hmut : MemMutRange m m' tb (toff.toInt.toNat + 4 * idx + 2)
      (toff.toInt.toNat + 4 * idx + 4) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) (by rw [ho]; omega) (Nat.le_refl _)
      (by rw [hbs_len, hsz2]; omega)
      (fun blk0 hb0 => by rw [htb, Option.some.injEq] at hb0; subst blk0; exact ⟨_, hblk', ⟨BlockMetaEq.refl tblk, fun _ => rfl⟩⟩)
  have htbl' : ArraySlice tags m' tb toff codeCTy cap true := by
    refine ⟨htbl.elemSzPos, htbl.elemAlPos, htbl.elemAlDvd, ⟨_, hblk', fun _ => hperm, ?_, ?_⟩⟩
    · rw [sizeofTy_codeCTy]; exact hin
    · rw [alignofTy_codeCTy]; exact hal
  exact ⟨m', hwr, htbl', hmut, hrd⟩

theorem codeSlotEntryValid_invalid {isRoot isDist : Bool} {count root bits : Nat}
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15) (hbr : if isRoot then bits ≤ root else root + bits ≤ 15) :
    CodeSlotEntryValid isRoot isDist count root 64 bits 0 := by
  refine ⟨hb1, hb15, hbr, ?_⟩
  have h16 : (64 &&& 16) = 0 := by decide
  simp [h16]

theorem codeSlotEntryValid_literal {isRoot : Bool} {count root bits val : Nat}
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15) (hbr : if isRoot then bits ≤ root else root + bits ≤ 15)
    (hval : val ≤ 258) :
    CodeSlotEntryValid isRoot false count root 0 bits val := by
  refine ⟨hb1, hb15, hbr, ?_⟩
  simp [hval]

theorem codeSlotEntryValid_eob {isRoot isDist : Bool} {count root bits : Nat}
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15) (hbr : if isRoot then bits ≤ root else root + bits ≤ 15) :
    CodeSlotEntryValid isRoot isDist count root 96 bits 0 := by
  refine ⟨hb1, hb15, hbr, ?_⟩
  have h16 : (96 &&& 16) = 0 := by decide
  simp [h16]

theorem codeSlotEntryValid_subtable {isDist : Bool} {count root curr nextOff : Nat}
    (hr1 : 1 ≤ root) (hc1 : 1 ≤ curr) (hcr : curr + root ≤ 15)
    (hno : 2 ^ root ≤ nextOff) (hu : nextOff + 2 ^ curr ≤ count) :
    CodeSlotEntryValid true isDist count root curr root nextOff := by
  refine ⟨hr1, by omega, Nat.le_refl _, ?_⟩
  have hlt16 : curr < 16 := by omega
  have h16 : curr &&& 16 = 0 := by
    have : ∀ x : Fin 16, x.val &&& 16 = 0 := by decide
    exact this ⟨curr, hlt16⟩
  have h64 : curr &&& 64 = 0 := by
    have : ∀ x : Fin 16, x.val &&& 64 = 0 := by decide
    exact this ⟨curr, hlt16⟩
  have hne0 : curr ≠ 0 := by omega
  have hshl : 1 <<< curr = 2 ^ curr := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [h16, ne_eq, not_true_eq_false, ↓reduceIte, h64, hne0, hshl]
  exact ⟨trivial, hc1, trivial, hcr, hno, hu⟩

theorem codeSlotEntryValid_lbase {isRoot : Bool} {count root bits idx : Nat}
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15) (hbr : if isRoot then bits ≤ root else root + bits ≤ 15)
    (hidx : idx < 29) :
    CodeSlotEntryValid isRoot false count root
      (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableLextVals[idx]!).toNat).toNat
      bits
      (BitVec.ofInt 16 inflateTableLbaseVals[idx]!).toNat := by
  have hv := lbase_lext_entry_valid ⟨idx, hidx⟩
  dsimp only at hv
  rcases hv with ⟨h16, h15, h64, hv3, hv258⟩
  refine ⟨hb1, hb15, hbr, ?_⟩
  simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
  exact ⟨h15, h64, hv3, hv258⟩

theorem codeSlotEntryValid_dbase {isRoot : Bool} {count root bits idx : Nat}
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15) (hbr : if isRoot then bits ≤ root else root + bits ≤ 15)
    (hidx : idx < 32) :
    CodeSlotEntryValid isRoot true count root
      (BitVec.ofInt 8 (BitVec.ofInt 16 inflateTableDextVals[idx]!).toNat).toNat
      bits
      (BitVec.ofInt 16 inflateTableDbaseVals[idx]!).toNat := by
  have hv := dbase_dext_entry_valid ⟨idx, hidx⟩
  dsimp only at hv
  refine ⟨hb1, hb15, hbr, ?_⟩
  rcases hv with ⟨h16, h15, h64, hv1, hv32⟩ | ⟨h16, h64⟩
  · simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ⟨h15, h64, hv1, hv32⟩
  · simp only [h16, ne_eq, not_true_eq_false, ↓reduceIte, h64, false_and]
    exact Or.inr not_false

end InflateTable

end Zlib.Proof
