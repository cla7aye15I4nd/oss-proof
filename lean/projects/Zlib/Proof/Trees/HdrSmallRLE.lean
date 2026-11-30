import Zlib.Proof.Trees.HdrSmallAssemble

/-!
# Zero-symbol coverage and zero-chunk counts of the RLE (`Zlib.Proof.TreesHdrSmallRLE`)

`rle_zero_inv`: from any start position `m`, along `rleRun`,
* `Zc = φ₀ + 3 φ₁₇ + 11 φ₁₈` grows by at most the number of zero positions, and
* `69 · (φ₀ + 2 φ₁₇ + 2 φ₁₈)` grows by at most `138 ·` (nonzero positions) `+` (zero positions)
(each zero chunk costs `≤ 2` and is paid by the nonzero position before it, or, for a chunk
flushed at the maximal count `138`, by its 138 zeros).
-/

namespace Zlib.Proof.HdrSmall

open Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesHdrSmall

/-- Zero-weighted coverage sum `φ₀ + 3 φ₁₇ + 11 φ₁₈`. -/
def zc (f : Nat → Nat) : Nat := f 0 + 3 * f 17 + 11 * f 18

/-- Zero-chunk weight `φ₀ + 2 φ₁₇ + 2 φ₁₈`. -/
def zw (f : Nat → Nat) : Nat := f 0 + 2 * f 17 + 2 * f 18

/-- Open zero chunk length of a state. -/
def oz (st : RleState) : Nat := if st.nextlen = 0 then st.count else 0

/-- Pending zero chunk indicator. -/
def pz (st : RleState) : Nat := if st.nextlen = 0 then 1 else 0

/-- Zero / nonzero positions in `[m, n)`. -/
def zIn (len : Nat → Nat) (m n : Nat) : Nat := rs (fun i => if m ≤ i ∧ len i = 0 then 1 else 0) n
def nzIn (len : Nat → Nat) (m n : Nat) : Nat := rs (fun i => if m ≤ i ∧ len i ≠ 0 then 1 else 0) n

theorem zIn_self (len : Nat → Nat) (m : Nat) : zIn len m m = 0 :=
  rs_eq_zero (fun i hi => ite_eq_right (fun h => absurd h.1 (by omega)))

theorem nzIn_self (len : Nat → Nat) (m : Nat) : nzIn len m m = 0 :=
  rs_eq_zero (fun i hi => ite_eq_right (fun h => absurd h.1 (by omega)))

theorem flush_zero_vals {prev : Int} {c1 minCnt : Nat} :
    rleFlushFreq 0 prev c1 minCnt 0 = (if c1 < minCnt then c1 else 0) ∧
    rleFlushFreq 0 prev c1 minCnt 17 = (if c1 < minCnt then 0 else if c1 ≤ 10 then 1 else 0) ∧
    rleFlushFreq 0 prev c1 minCnt 18 = (if c1 < minCnt then 0 else if c1 ≤ 10 then 0 else 1) := by
  unfold rleFlushFreq
  refine ⟨?_, ?_, ?_⟩ <;> by_cases h : c1 < minCnt <;> simp [h] <;> split <;> simp

theorem flush_nz_vals {cur : Nat} {prev : Int} {c1 minCnt : Nat} (hc : cur ≠ 0) (hc15 : cur ≤ 15) :
    rleFlushFreq cur prev c1 minCnt 0 = 0 ∧ rleFlushFreq cur prev c1 minCnt 17 = 0 ∧
    rleFlushFreq cur prev c1 minCnt 18 = 0 := by
  have h1 : (0 : Nat) ≠ cur := fun h => hc h.symm
  have h2 : (17 : Nat) ≠ cur := by omega
  have h3 : (18 : Nat) ≠ cur := by omega
  unfold rleFlushFreq
  refine ⟨?_, ?_, ?_⟩ <;> by_cases h : c1 < minCnt <;> simp [h, hc, h1, h2, h3]

/-- **Zero invariant** of the RLE scan from position `m`. -/
theorem rle_zero_inv {len : Nat → Nat} {maxCode : Nat} (hlen : ∀ i ≤ maxCode, len i ≤ 15) (m : Nat) :
    ∀ n, m ≤ n → n ≤ maxCode + 1 →
      zc (rleRun len maxCode n).2 + oz (rleRun len maxCode n).1 ≤
        zc (rleRun len maxCode m).2 + oz (rleRun len maxCode m).1 + zIn len m n ∧
      69 * zw (rleRun len maxCode n).2 + 138 * pz (rleRun len maxCode n).1 + oz (rleRun len maxCode n).1 ≤
        69 * zw (rleRun len maxCode m).2 + 138 * pz (rleRun len maxCode m).1 +
          oz (rleRun len maxCode m).1 + 138 * nzIn len m n + zIn len m n
  | 0, h, _ => by
    have : m = 0 := by omega
    subst this; rw [zIn_self, nzIn_self]; omega
  | n + 1, h, hn => by
    by_cases hmn : m = n + 1
    · subst hmn; rw [zIn_self, nzIn_self]; omega
    have ih := rle_zero_inv hlen m n (by omega) (by omega)
    have hok := rleRun_ok hlen n (by omega)
    rcases hok with ⟨_, _, hnxt, _, hcnt, _, hmin3, _, _, hz, _, _⟩
    have hcur : (rleRun len maxCode n).1.nextlen = len n := by
      rw [hnxt]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
    have hZs : zIn len m (n + 1) = zIn len m n + (if len n = 0 then 1 else 0) := by
      unfold zIn; rw [rs_succ]; simp only [show m ≤ n by omega, true_and]
    have hNZ : nzIn len m (n + 1) = nzIn len m n + (if len n = 0 then 0 else 1) := by
      unfold nzIn; rw [rs_succ]; simp only [show m ≤ n by omega, true_and]
      by_cases h0 : len n = 0 <;> simp [h0]
    rw [hZs, hNZ]
    generalize hst : (rleRun len maxCode n).1 = st at ih hcur hcnt hmin3 hz
    generalize hfr : (rleRun len maxCode n).2 = fr at ih
    have hrun : rleRun len maxCode (n + 1) = (rleStep st (rleExtLen len maxCode (n + 1)) |>.1,
        fun b => fr b + (rleStep st (rleExtLen len maxCode (n + 1))).2 b) := by
      simp only [rleRun, hst, hfr]
    rw [hrun]
    generalize rleExtLen len maxCode (n + 1) = nxt
    unfold rleStep
    by_cases hcont : st.count + 1 < st.maxCnt ∧ st.nextlen = nxt
    · simp only [ite_eq_left hcont]
      unfold zc zw oz pz at ih ⊢
      simp only [Nat.add_zero]
      rw [← hcont.2]
      by_cases h0 : st.nextlen = 0
      · simp only [h0, ↓reduceIte] at ih ⊢
        rw [hcur] at h0; simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte] at ih ⊢
        rw [hcur] at h0; simp only [h0, ↓reduceIte]; omega
    · simp only [ite_eq_right hcont, rleNextAfterFlush]
      unfold zc zw oz pz at ih ⊢
      simp only
      by_cases h0 : st.nextlen = 0
      · obtain ⟨hmx, hmn3⟩ := hz h0
        obtain ⟨e0, e17, e18⟩ := flush_zero_vals (prev := st.prevlen) (c1 := st.count + 1)
          (minCnt := st.minCnt)
        rw [h0, e0, e17, e18]
        simp only [h0, ↓reduceIte] at ih
        have hl0 : len n = 0 := by rw [← hcur]; exact h0
        simp only [hl0, ↓reduceIte]
        rw [hmn3] at e0 e17 e18 ⊢
        by_cases hnx : nxt = 0
        · have hc138 : st.count + 1 = 138 := by
            have : ¬ (st.count + 1 < st.maxCnt) := fun hh => hcont ⟨hh, by rw [h0, hnx]⟩
            omega
          simp only [hnx, ↓reduceIte, show ¬ (st.count + 1 < 3) by omega,
            show ¬ (st.count + 1 ≤ 10) by omega]
          constructor <;> omega
        · simp only [hnx, ↓reduceIte]
          constructor
          · by_cases h3 : st.count + 1 < 3
            · simp only [h3, ↓reduceIte]; omega
            · simp only [h3, ↓reduceIte]
              by_cases h10 : st.count + 1 ≤ 10 <;> simp only [h10, ↓reduceIte] <;> omega
          · by_cases h3 : st.count + 1 < 3
            · simp only [h3, ↓reduceIte]; omega
            · simp only [h3, ↓reduceIte]
              by_cases h10 : st.count + 1 ≤ 10 <;> simp only [h10, ↓reduceIte] <;> omega
      · obtain ⟨e0, e17, e18⟩ := flush_nz_vals (prev := st.prevlen) (c1 := st.count + 1)
          (minCnt := st.minCnt) h0 (by rw [hcur]; exact hlen n (by omega))
        rw [e0, e17, e18]
        simp only [h0, ↓reduceIte] at ih
        have hl0 : len n ≠ 0 := by rw [← hcur]; exact h0
        simp only [hl0, ↓reduceIte]
        by_cases hnx : nxt = 0
        · simp only [hnx, ↓reduceIte]; constructor <;> omega
        · simp only [hnx, ↓reduceIte]; constructor <;> omega

/-! ## Position counts -/

theorem nz_eq_S11 (len : Nat → Nat) (lo N : Nat) (h11 : ∀ i < N, lo ≤ i → len i ≤ 11) :
    nzIn len lo N = S11 (cntIn len lo N) := by
  have hr := regroup_cnt len (fun l => if l = 0 then 0 else 1) lo (by simp) N h11
  have e1 : nzIn len lo N = rs (fun i => if lo ≤ i then (fun l => if l = 0 then 0 else 1) (len i) else 0) N :=
    rs_congr (fun i _ => by by_cases h1 : lo ≤ i <;> by_cases h2 : len i = 0 <;> simp [h1, h2])
  rw [e1, hr]; simp only [S11]; simp

theorem z_add_nz (len : Nat → Nat) (lo : Nat) : ∀ N, lo ≤ N → zIn len lo N + nzIn len lo N = N - lo
  | 0, h => by have : lo = 0 := by omega
               subst this; simp [zIn, nzIn]
  | N + 1, h => by
    by_cases hN : lo = N + 1
    · subst hN; rw [zIn_self, nzIn_self]; omega
    · have ih := z_add_nz len lo N (by omega)
      unfold zIn nzIn at ih ⊢
      rw [rs_succ, rs_succ]
      have hlo : lo ≤ N := by omega
      by_cases h0 : len N = 0
      · rw [ite_eq_left ⟨hlo, h0⟩, ite_eq_right (fun h => h.2 h0)]; omega
      · rw [ite_eq_right (fun h => h0 h.2), ite_eq_left ⟨hlo, h0⟩]; omega

theorem zIn_split (len : Nat → Nat) (lo a : Nat) (hla : lo ≤ a) :
    ∀ N, a ≤ N → zIn len lo N = zIn len lo a + zIn len a N
  | 0, h => by have : a = 0 := by omega
               subst this; rw [zIn_self]; omega
  | N + 1, h => by
    by_cases ha : a = N + 1
    · subst ha; rw [zIn_self]; omega
    · have ih := zIn_split len lo a hla N (by omega)
      unfold zIn at ih ⊢
      rw [rs_succ, rs_succ, ih]
      have h1 : lo ≤ N := by omega
      have h2 : a ≤ N := by omega
      by_cases h0 : len N = 0
      · rw [ite_eq_left ⟨h1, h0⟩, ite_eq_left ⟨h2, h0⟩]; omega
      · rw [ite_eq_right (fun h => h0 h.2), ite_eq_right (fun h => h0 h.2)]; omega

theorem nzIn_split (len : Nat → Nat) (lo a : Nat) (hla : lo ≤ a) :
    ∀ N, a ≤ N → nzIn len lo N = nzIn len lo a + nzIn len a N
  | 0, h => by have : a = 0 := by omega
               subst this; rw [nzIn_self]; omega
  | N + 1, h => by
    by_cases ha : a = N + 1
    · subst ha; rw [nzIn_self]; omega
    · have ih := nzIn_split len lo a hla N (by omega)
      unfold nzIn at ih ⊢
      rw [rs_succ, rs_succ, ih]
      have h1 : lo ≤ N := by omega
      have h2 : a ≤ N := by omega
      by_cases h0 : len N = 0
      · rw [ite_eq_right (fun h => h.2 h0), ite_eq_right (fun h => h.2 h0)]; omega
      · rw [ite_eq_left ⟨h1, h0⟩, ite_eq_left ⟨h2, h0⟩]; omega

theorem rleRun_zero_init (len : Nat → Nat) (maxCode : Nat) :
    zc (rleRun len maxCode 0).2 = 0 ∧ zw (rleRun len maxCode 0).2 = 0 ∧ oz (rleRun len maxCode 0).1 = 0 := by
  refine ⟨by simp [rleRun, zc], by simp [rleRun, zw], ?_⟩
  unfold oz; simp only [rleRun, rleInit]; exact ite_self _

/-! ## Dummy counts -/

theorem dum_S11 {F len : Nat → Nat} {M N D : Nat} (hN : N ≤ M) (hdo : TreesHdrSmall.DummyOnly F len M)
    (hsh : DummyShape F len M) (hD : ∀ i < M, len i ≤ D) (hDj : ∃ j < M, len j = D) (hD1 : 1 ≤ D) :
    S11 (dumIn F len 0 N) ≤ if D = 1 then 3 else 0 := by
  by_cases h1 : D = 1
  · rw [ite_eq_left h1]
    have hz : ∀ l, 2 ≤ l → dumIn F len 0 N l = 0 := fun l hl =>
      rs_eq_zero (fun i hi => ite_eq_right (fun h => by have := hD i (by omega); omega))
    have h1' : dumIn F len 0 N 1 ≤ 3 := by
      have : dumIn F len 0 N 1 ≤ rs (fun i => if i ≤ 2 then 1 else 0) N :=
        rs_le (fun i hi => by
          by_cases hc : 0 ≤ i ∧ len i = 1 ∧ F i = 0
          · rw [ite_eq_left hc, ite_eq_left (hdo i (by omega) hc.2.2 (by omega))]; exact Nat.le_refl _
          · rw [ite_eq_right hc]; exact Nat.zero_le _)
      have h3 : ∀ K, rs (fun i => if i ≤ 2 then 1 else 0) K ≤ 3 := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          rw [rs_succ]
          by_cases hK : K ≤ 2
          · rw [ite_eq_left hK]
            have : rs (fun i => if i ≤ 2 then 1 else 0) K ≤ K :=
              Nat.le_trans (rs_le (fun i _ => show (if i ≤ 2 then 1 else 0) ≤ 1 by split <;> omega))
                (by rw [rs_const]; omega)
            omega
          · rw [ite_eq_right hK]; omega
      exact Nat.le_trans this (h3 N)
    simp only [S11, hz 2 (by omega), hz 3 (by omega), hz 4 (by omega), hz 5 (by omega), hz 6 (by omega),
      hz 7 (by omega), hz 8 (by omega), hz 9 (by omega), hz 10 (by omega), hz 11 (by omega)]
    omega
  · rw [ite_eq_right h1]
    obtain ⟨j, hj, hjD⟩ := hDj
    have hno : ¬ ∃ i < M, F i = 0 ∧ len i ≠ 0 := fun hex => by
      have := hsh hex j hj; omega
    have hz : ∀ l, 1 ≤ l → dumIn F len 0 N l = 0 := fun l hl =>
      rs_eq_zero (fun i hi => ite_eq_right (fun h => hno ⟨i, by omega, h.2.2, by omega⟩))
    simp only [S11, hz 1 (by omega), hz 2 (by omega), hz 3 (by omega), hz 4 (by omega), hz 5 (by omega),
      hz 6 (by omega), hz 7 (by omega), hz 8 (by omega), hz 9 (by omega), hz 10 (by omega),
      hz 11 (by omega)]
    omega

/-! ## The residual facts -/

section RLEF
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

set_option maxHeartbeats 1000000 in
theorem rlefacts_vOf {DL DD : Nat} (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29)
    (hl11 : ∀ i < 286, lLen i ≤ 11) (hd11 : ∀ i < 30, dLen i ≤ 11) (h256 : lLen 256 ≠ 0)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hdumD : DummyOnly (symDtreeFreq pblk litBuf n) dLen 30)
    (hshL : DummyShape (symLtreeFreq pblk litBuf n) lLen 286)
    (hshD : DummyShape (symDtreeFreq pblk litBuf n) dLen 30)
    (hDL : ∀ i < 286, lLen i ≤ DL) (hDLj : ∃ j < 286, lLen j = DL)
    (hDD1 : 1 ≤ DD) (hDD : ∀ i < 30, dLen i ≤ DD) (hDDj : ∃ j < 30, dLen j = DD)
    (hmaxDv : 1 ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD DD) :
    RLEFacts DL DD (vOf pblk litBuf n maxL maxD hdr lLen dLen) := by
  have hl15 : ∀ i ≤ maxL, lLen i ≤ 15 := fun i hi => by have := hl11 i (by omega); omega
  have hd15 : ∀ i ≤ maxD, dLen i ≤ 15 := fun i hi => by have := hd11 i (by omega); omega
  obtain ⟨i0c, i0w, i0o⟩ := rleRun_zero_init lLen maxL
  obtain ⟨j0c, j0w, j0o⟩ := rleRun_zero_init dLen maxD
  -- region A
  obtain ⟨aC, aW⟩ := rle_zero_inv hl15 0 256 (by omega) (by omega)
  -- region B (from 256)
  obtain ⟨bC, bW⟩ := rle_zero_inv hl15 256 (maxL + 1) (by omega) (Nat.le_refl _)
  -- distance tree
  obtain ⟨dC, dW⟩ := rle_zero_inv hd15 0 (maxD + 1) (by omega) (Nat.le_refl _)
  rw [i0c, i0o] at aC; rw [i0w, i0o] at aW; rw [j0c, j0o] at dC; rw [j0w, j0o] at dW
  -- the state at 256 has a nonzero next length
  have hok := rleRun_ok hl15 256 (by omega)
  have hnx256 : (rleRun lLen maxL 256).1.nextlen = lLen 256 := by
    rw [hok.2.2.1]; unfold rleExtLen; simp only [show (256 : Nat) ≤ maxL by omega, ↓reduceIte]
  have hoz256 : oz (rleRun lLen maxL 256).1 = 0 := by unfold oz; rw [hnx256]; simp [h256]
  have hpz256 : pz (rleRun lLen maxL 256).1 = 0 := by unfold pz; rw [hnx256]; simp [h256]
  rw [hoz256] at bC; rw [hoz256, hpz256] at bW
  -- monotonicity of the counts from 256 to the end
  have m0 := rleRun_freq_mono lLen maxL 0 256 (maxL + 1) (by omega)
  have m17 := rleRun_freq_mono lLen maxL 17 256 (maxL + 1) (by omega)
  have m18 := rleRun_freq_mono lLen maxL 18 256 (maxL + 1) (by omega)
  -- position counts
  have zA := z_add_nz lLen 0 256 (by omega)
  have nzA := nz_eq_S11 lLen 0 256 (fun i hi _ => hl11 i (by omega))
  have zB1 := zIn_split lLen 256 (maxL + 1) (by omega) 286 (by omega)
  have zB2 := z_add_nz lLen 256 286 (by omega)
  have nzB1 := nzIn_split lLen 256 (maxL + 1) (by omega) 286 (by omega)
  have nzB2 := nzIn_split lLen 256 257 (by omega) 286 (by omega)
  have nzB3 := nz_eq_S11 lLen 257 286 (fun i hi _ => hl11 i hi)
  have nz256 : nzIn lLen 256 257 = 1 := by
    unfold nzIn; rw [rs_succ, rs_eq_zero (fun i hi => ite_eq_right (fun h => absurd h.1 (by omega)))]
    simp [h256]
  have zD1 := zIn_split dLen 0 (maxD + 1) (by omega) 30 (by omega)
  have zD2 := z_add_nz dLen 0 30 (by omega)
  have nzD1 := nzIn_split dLen 0 (maxD + 1) (by omega) 30 (by omega)
  have nzD3 := nz_eq_S11 dLen 0 30 (fun i hi _ => hd11 i hi)
  -- S11 of the `hB` field equals the count over `[257, 286)`
  have eB : S11 (fun l => if l = 0 then 0 else cntIn lLen 257 286 l) = S11 (cntIn lLen 257 286) := by
    simp only [S11]; simp
  have hzw : ∀ f : Nat → Nat, zw f ≤ zc f := fun f => by unfold zw zc; omega
  unfold zc at aC bC dC
  unfold zw at aW bW dW
  have rA0 : rleA lLen maxL 0 = (rleRun lLen maxL 256).2 0 := by unfold rleA; rfl
  have rA17 : rleA lLen maxL 17 = (rleRun lLen maxL 256).2 17 := by unfold rleA; rfl
  have rA18 : rleA lLen maxL 18 = (rleRun lLen maxL 256).2 18 := by unfold rleA; rfl
  have tL : ∀ s, rleTotalFreq lLen maxL s = (rleRun lLen maxL (maxL + 1)).2 s := fun s => rfl
  have tD : ∀ s, rleTotalFreq dLen maxD s = (rleRun dLen maxD (maxD + 1)).2 s := fun s => rfl
  have zBn := z_add_nz lLen 257 286 (by omega)
  have hpz0L : pz (rleRun lLen maxL 0).1 ≤ 1 := by unfold pz; split <;> omega
  have hpz0D : pz (rleRun dLen maxD 0).1 ≤ 1 := by unfold pz; split <;> omega
  have hpzE : 0 ≤ pz (rleRun lLen maxL (maxL + 1)).1 := Nat.zero_le _
  rw [← rA0, ← rA17, ← rA18, ← tL, ← tL, ← tL] at bC bW
  rw [← rA0, ← rA17, ← rA18] at aC aW
  rw [← tD, ← tD, ← tD] at dC dW
  rw [← rA0, ← tL] at m0; rw [← rA17, ← tL] at m17; rw [← rA18, ← tL] at m18
  refine
    { covZA := ?_, covZB := ?_, covZD := ?_, runsA := ?_, runsB := ?_, runsD := ?_,
      runsZA := ?_, runsZB := ?_, runsZD := ?_, chunkA := ?_, chunkB := ?_, chunkD := ?_,
      dummies := ?_, dummiesL := ?_, maxD := hmaxDv }
  · rw [vOf_z0A, vOf_z17A, vOf_z18A, vOf_hA]; omega
  · rw [vOf_z0B, vOf_z17B, vOf_z18B, vOf_hB, eB]; omega
  · rw [vOf_z0D, vOf_z17D, vOf_z18D, vOf_hD]; omega
  · rw [vOf_RA, vOf_hA]; omega
  · rw [vOf_RB, vOf_hB]; omega
  · rw [vOf_RD, vOf_hD]; omega
  · rw [vOf_RA, vOf_hA]; omega
  · rw [vOf_RB, vOf_hB, eB]; omega
  · rw [vOf_RD, vOf_hD]; omega
  · rw [vOf_z0A, vOf_z17A, vOf_z18A, vOf_RA]; omega
  · rw [vOf_z0B, vOf_z17B, vOf_z18B, vOf_RB, eB]; omega
  · rw [vOf_z0D, vOf_z17D, vOf_z18D, vOf_RD]; omega
  · rw [vOf_dd]; exact dum_S11 (Nat.le_refl 30) hdumD hshD hDD hDDj hDD1
  · rw [vOf_da]
    obtain ⟨j, hj, hjD⟩ := hDLj
    have hDL1 : 1 ≤ DL := by have := hDL 256 (by decide); omega
    exact dum_S11 (show 256 ≤ 286 by omega) hdumL hshL hDL ⟨j, hj, hjD⟩ hDL1

end RLEF

/-- RLE symbols above the largest length do not occur: lengths `≤ K`, `K < s ≤ 15`. -/
theorem rle_zero_above {len : Nat → Nat} {maxCode K s : Nat} (hlen : ∀ i ≤ maxCode, len i ≤ K)
    (hKs : K < s) (hs : s ≤ 15) : rleTotalFreq len maxCode s = 0 := by
  have h := rle_cov_len (len := len) (maxCode := maxCode)
    (fun i hi => by have := hlen i hi; omega) hs
  have : cntIn len 0 (maxCode + 1) s = 0 :=
    rs_eq_zero (fun i hi => ite_eq_right (fun h => by have := hlen i (by omega); omega))
  omega

end Zlib.Proof.HdrSmall
