import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.BuildTreeSetup
import Zlib.Proof.Trees.BuildTree

/-!
# `scan_tree` & `build_bl_tree` Verification (`Zlib.Proof.TreesScan`)

Provides:
1. Pure RLE model (`RleState`, `rleStep`, `rleRun`, `rleTotalFreq`, `rleTotalBits`) shared by
   `scan_tree` and `send_tree`, including exact equality between `rleTotalBits` and the `bl_tree`
   weighted length sum (`rleTotalBits_eq_opt`), the universal `≤ 7 * (maxCode + 1)` bound, and
   existence of a nonzero literal length code in `1..15` (`rleTotalFreq_has_lit_code`) ensuring
   `3 ≤ max_blindex ≤ 18`.
2. `scanTreeSpec : FrozenCallSpec` for `scan_tree`.
3. `buildBlTreeSpec : FrozenCallSpec` for `build_bl_tree`.
-/

namespace Zlib.Proof.TreesScan

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesBuildTree

set_option maxRecDepth 4096

/-! ## 1. Shared Global Array & RLE Pure Model -/

/-- Evaluate a global array identifier `gName` in `baseEnv` (decaying `.array el (some n)` to `.ptr el`). -/
theorem vcExprR_gArr
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {gName : String} {b : BlockId} {el : CTy} {n : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hr : s.regs.lookup gName = none)
    (hs : s.stack.lookup gName = none)
    (hg : baseEnv.lookup gName = some (b, .array el (some n)))
    (hk : K (.ptr b 0) (.ptr el) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.var gName) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_var_mk, hr, vcVarCont_none, hs, hg]
  dsimp only [vcReadHeapPlace, CTy.unqual, CTy.decay]
  exact hk

/-- `bl_order[r]` as a `Nat` (`r < 19`). -/
def blOrderNat (r : Nat) : Nat := (Zlib.Trees.treesTU_vals_bl_order[r]!).toNat

theorem blOrderNat_lt_19 {r : Nat} (hr : r < 19) : blOrderNat r < 19 := by
  have hall : (List.range 19).all (fun k => decide (blOrderNat k < 19)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r (List.mem_range.mpr hr))

theorem blOrderNat_bv_eq {r : Nat} (hr : r < 19) :
    BitVec.ofInt 8 Zlib.Trees.treesTU_vals_bl_order[r]! = BitVec.ofNat 8 (blOrderNat r) := by
  have hnn : 0 ≤ Zlib.Trees.treesTU_vals_bl_order[r]! := by
    have hall : (List.range 19).all (fun k => decide (0 ≤ Zlib.Trees.treesTU_vals_bl_order[k]!)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r (List.mem_range.mpr hr))
  unfold blOrderNat
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hnn]

theorem blOrderNat_mem_of_lit {b : Nat} (hb1 : 1 ≤ b) (hb15 : b ≤ 15) :
    ∃ r, 3 ≤ r ∧ r < 19 ∧ blOrderNat r = b := by
  have hall : (List.range 16).all (fun b0 =>
      if 1 ≤ b0 then (List.range 19).any (fun r => decide (3 ≤ r ∧ blOrderNat r = b0)) else true) = true := by
    decide
  have hmem := List.all_eq_true.mp hall b (List.mem_range.mpr (by omega))
  simp only [hb1, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hmem
  rcases hmem with ⟨r, hr19, hr3, heq⟩
  exact ⟨r, hr3, hr19, heq⟩

theorem blMaxIdx_ge_3_of_used {used : Nat → Bool} {r : Nat}
    (hr3 : 3 ≤ r) (hr18 : r ≤ 18) (hu : used r = true) :
    3 ≤ blMaxIdx used 18 := by
  apply Classical.byContradiction
  intro hlt
  have hle2 : blMaxIdx used 18 < r := by omega
  have hf := blMaxIdx_suffix used 18 r hle2 hr18
  rw [hu] at hf; cases hf

/-- Sentinel-extended length array (`tree[max_code + 1].Len = 0xffff = 65535`). -/
def rleExtLen (lenFn : Nat → Nat) (maxCode i : Nat) : Nat :=
  if i ≤ maxCode then lenFn i else 65535

structure RleState where
  prevlen : Int
  nextlen : Nat
  count   : Nat
  maxCnt  : Nat
  minCnt  : Nat

def rleInit (len0 : Nat) : RleState :=
  { prevlen := -1
    nextlen := len0
    count   := 0
    maxCnt  := if len0 = 0 then 138 else 7
    minCnt  := if len0 = 0 then 3 else 4 }

def rleFlushFreq (cur : Nat) (prev : Int) (c1 minCnt : Nat) (b : Nat) : Nat :=
  if c1 < minCnt then
    if b = cur then c1 else 0
  else if cur ≠ 0 then
    (if (cur : Int) ≠ prev ∧ b = cur then 1 else 0) + (if b = 16 then 1 else 0)
  else if c1 ≤ 10 then
    if b = 17 then 1 else 0
  else
    if b = 18 then 1 else 0

def rleFlushBits (cur : Nat) (prev : Int) (c1 minCnt : Nat) (blLen : Nat → Nat) : Nat :=
  if c1 < minCnt then
    c1 * blLen cur
  else if cur ≠ 0 then
    (if (cur : Int) ≠ prev then blLen cur else 0) + blLen 16 + 2
  else if c1 ≤ 10 then
    blLen 17 + 3
  else
    blLen 18 + 7

def rleNextAfterFlush (cur nxt : Nat) : RleState :=
  { prevlen := (cur : Int)
    nextlen := nxt
    count   := 0
    maxCnt  := if nxt = 0 then 138 else if cur = nxt then 6 else 7
    minCnt  := if nxt = 0 then 3 else if cur = nxt then 3 else 4 }

def rleStep (st : RleState) (nxt : Nat) : RleState × (Nat → Nat) :=
  let cur := st.nextlen
  let c1 := st.count + 1
  if c1 < st.maxCnt ∧ cur = nxt then
    ({ st with nextlen := nxt, count := c1 }, fun _ => 0)
  else
    (rleNextAfterFlush cur nxt, rleFlushFreq cur st.prevlen c1 st.minCnt)

def rleRun (lenFn : Nat → Nat) (maxCode : Nat) : Nat → RleState × (Nat → Nat)
  | 0 => (rleInit (rleExtLen lenFn maxCode 0), fun _ => 0)
  | n + 1 =>
    let (st, f) := rleRun lenFn maxCode n
    let (st', df) := rleStep st (rleExtLen lenFn maxCode (n + 1))
    (st', fun b => f b + df b)

def rleBitsRun (lenFn : Nat → Nat) (maxCode : Nat) (blLen : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let (st, _) := rleRun lenFn maxCode n
    let cur := st.nextlen
    let nxt := rleExtLen lenFn maxCode (n + 1)
    let c1 := st.count + 1
    rleBitsRun lenFn maxCode blLen n +
      if c1 < st.maxCnt ∧ cur = nxt then 0 else rleFlushBits cur st.prevlen c1 st.minCnt blLen

def rleTotalFreq (lenFn : Nat → Nat) (maxCode : Nat) : Nat → Nat :=
  (rleRun lenFn maxCode (maxCode + 1)).2

def rleTotalBits (lenFn : Nat → Nat) (maxCode : Nat) (blLen : Nat → Nat) : Nat :=
  rleBitsRun lenFn maxCode blLen (maxCode + 1)

theorem rleRun_congr {f1 f2 : Nat → Nat} {maxCode : Nat}
    (heq : ∀ i ≤ maxCode, f1 i = f2 i) :
    ∀ k ≤ maxCode + 1,
      (rleRun f1 maxCode k).1 = (rleRun f2 maxCode k).1 ∧
      ∀ b, (rleRun f1 maxCode k).2 b = (rleRun f2 maxCode k).2 b
  | 0, _ => by
    have h0 : rleExtLen f1 maxCode 0 = rleExtLen f2 maxCode 0 := by
      unfold rleExtLen; rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]; exact heq 0 (Nat.zero_le _)
    rw [rleRun, rleRun, h0]; exact ⟨rfl, fun _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := rleRun_congr heq k (by omega)
    have hext : rleExtLen f1 maxCode (k + 1) = rleExtLen f2 maxCode (k + 1) := by
      unfold rleExtLen
      by_cases hj : k + 1 ≤ maxCode
      · rw [ite_eq_left hj, ite_eq_left hj]; exact heq (k + 1) hj
      · rw [ite_eq_right hj, ite_eq_right hj]
    simp only [rleRun, ih1, hext]
    exact ⟨trivial, fun b => by rw [ih2 b]⟩

def RleState.ok (lenFn : Nat → Nat) (maxCode n : Nat) (st : RleState) : Prop :=
  -1 ≤ st.prevlen ∧ st.prevlen ≤ 15 ∧
  st.nextlen = rleExtLen lenFn maxCode n ∧
  st.count ≤ n ∧ st.count < st.maxCnt ∧
  (n = maxCode + 1 → st.count = 0) ∧
  3 ≤ st.minCnt ∧ st.minCnt ≤ 4 ∧ st.maxCnt ≤ 138 ∧
  (st.nextlen = 0 → st.maxCnt = 138 ∧ st.minCnt = 3) ∧
  (st.nextlen ≠ 0 ∧ (st.nextlen : Int) = st.prevlen → st.maxCnt = 6 ∧ st.minCnt = 3) ∧
  (st.nextlen ≠ 0 ∧ (st.nextlen : Int) ≠ st.prevlen → st.maxCnt = 7 ∧ st.minCnt = 4)

theorem rleInit_ok {lenFn : Nat → Nat} {maxCode : Nat} :
    RleState.ok lenFn maxCode 0 (rleInit (rleExtLen lenFn maxCode 0)) := by
  unfold RleState.ok rleInit
  dsimp only
  split <;> refine ⟨by omega, by omega, rfl, by omega, by omega, fun h => by omega,
    by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> intro h <;> omega

theorem rleStep_ok {lenFn : Nat → Nat} {maxCode n : Nat} {st : RleState}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hn : n ≤ maxCode)
    (hok : RleState.ok lenFn maxCode n st) :
    RleState.ok lenFn maxCode (n + 1) (rleStep st (rleExtLen lenFn maxCode (n + 1))).1 := by
  rcases st with ⟨prevlen, nextlen, count, maxCnt, minCnt⟩
  rcases hok with ⟨hp1, hp2, hnxt, hcnt_n, hcnt_m, _, hmin3, hmin4, hmax138, hz, heq, hne⟩
  dsimp only at hp1 hp2 hnxt hcnt_n hcnt_m hmin3 hmin4 hmax138 hz heq hne
  have hcur_le : nextlen ≤ 15 := by
    rw [hnxt]; unfold rleExtLen; simp only [hn, ↓reduceIte]; exact hlen n hn
  unfold rleStep; dsimp only
  by_cases hcont : count + 1 < maxCnt ∧ nextlen = rleExtLen lenFn maxCode (n + 1)
  · rw [ite_eq_left hcont]; unfold RleState.ok; dsimp only
    rcases hcont with ⟨hc_lt, hcur_eq⟩
    have hn_lt : n < maxCode := by
      apply Classical.byContradiction; intro hge
      have heq_mc : n = maxCode := by omega
      subst heq_mc
      unfold rleExtLen at hcur_eq
      simp only [show ¬(n + 1 ≤ n) by omega, ↓reduceIte] at hcur_eq
      omega
    exact ⟨hp1, hp2, rfl, by omega, hc_lt, fun h => by omega, hmin3, hmin4, hmax138,
      fun h0 => hz (hcur_eq.trans h0),
      fun ⟨hnz, hep⟩ => heq ⟨by omega, by omega⟩,
      fun ⟨hnz, hnp⟩ => hne ⟨by omega, by omega⟩⟩
  · rw [ite_eq_right hcont]; unfold RleState.ok rleNextAfterFlush; dsimp only
    by_cases hnx0 : rleExtLen lenFn maxCode (n + 1) = 0
    · rw [ite_eq_left hnx0, ite_eq_left hnx0]
      exact ⟨by omega, by omega, rfl, by omega, by omega, fun _ => rfl,
        by omega, by omega, by omega, fun _ => ⟨rfl, rfl⟩,
        fun ⟨hnz, _⟩ => False.elim (hnz hnx0), fun ⟨hnz, _⟩ => False.elim (hnz hnx0)⟩
    · rw [ite_eq_right hnx0, ite_eq_right hnx0]
      by_cases hce : nextlen = rleExtLen lenFn maxCode (n + 1)
      · rw [ite_eq_left hce, ite_eq_left hce]
        exact ⟨by omega, by omega, rfl, by omega, by omega, fun _ => rfl,
          by omega, by omega, by omega, fun h0 => False.elim (hnx0 h0),
          fun _ => ⟨rfl, rfl⟩, fun ⟨_, hnp⟩ => False.elim (hnp (by omega))⟩
      · rw [ite_eq_right hce, ite_eq_right hce]
        exact ⟨by omega, by omega, rfl, by omega, by omega, fun _ => rfl,
          by omega, by omega, by omega, fun h0 => False.elim (hnx0 h0),
          fun ⟨_, hep⟩ => False.elim (hce (by omega)), fun _ => ⟨rfl, rfl⟩⟩

theorem rleRun_ok {lenFn : Nat → Nat} {maxCode : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    ∀ n ≤ maxCode + 1, RleState.ok lenFn maxCode n (rleRun lenFn maxCode n).1
  | 0, _ => rleInit_ok
  | n + 1, hn => by
    unfold rleRun; dsimp only
    exact rleStep_ok hlen (by omega) (rleRun_ok hlen n (by omega))

theorem rleBitsRun_congr {f1 f2 : Nat → Nat} {maxCode : Nat} {bl1 bl2 : Nat → Nat}
    (hf : ∀ i ≤ maxCode, f1 i = f2 i) (hbl : ∀ b < 19, bl1 b = bl2 b)
    (hlen : ∀ i ≤ maxCode, f1 i ≤ 15) :
    ∀ k ≤ maxCode + 1, rleBitsRun f1 maxCode bl1 k = rleBitsRun f2 maxCode bl2 k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := rleBitsRun_congr hf hbl hlen k (by omega)
    have hst := (rleRun_congr hf k (by omega)).1
    have hok := rleRun_ok hlen k (by omega)
    have hcur : (rleRun f1 maxCode k).1.nextlen ≤ 15 := by
      rw [hok.2.2.1]; unfold rleExtLen; rw [ite_eq_left (by omega)]; exact hlen k (by omega)
    have hext : rleExtLen f1 maxCode (k + 1) = rleExtLen f2 maxCode (k + 1) := by
      unfold rleExtLen
      by_cases hj : k + 1 ≤ maxCode
      · rw [ite_eq_left hj, ite_eq_left hj]; exact hf (k + 1) hj
      · rw [ite_eq_right hj, ite_eq_right hj]
    have hfb : rleFlushBits (rleRun f2 maxCode k).1.nextlen (rleRun f2 maxCode k).1.prevlen
        ((rleRun f2 maxCode k).1.count + 1) (rleRun f2 maxCode k).1.minCnt bl1 =
      rleFlushBits (rleRun f2 maxCode k).1.nextlen (rleRun f2 maxCode k).1.prevlen
        ((rleRun f2 maxCode k).1.count + 1) (rleRun f2 maxCode k).1.minCnt bl2 := by
      unfold rleFlushBits
      rw [hbl _ (by rw [← hst]; omega), hbl 16 (by decide), hbl 17 (by decide), hbl 18 (by decide)]
    simp only [rleBitsRun, ih, hst, hext, hfb]

theorem rleFlushFreq_sum_le {cur : Nat} {prev : Int} {c1 minCnt : Nat}
    (hcur : cur ≤ 15) (hmin : 3 ≤ minCnt) :
    rs (rleFlushFreq cur prev c1 minCnt) 19 ≤ c1 := by
  unfold rleFlushFreq
  by_cases hc : c1 < minCnt
  · simp only [hc, ↓reduceIte]
    have h19 : 19 = cur + (1 + (19 - cur - 1)) := by omega
    rw [h19, rs_split, rs_split, rs_succ, rs_zero]
    rw [rs_eq_zero (fun i hi => by simp [show i ≠ cur by omega]),
        rs_eq_zero (fun i _ => by simp)]
    simp
  · simp only [hc, ↓reduceIte]
    by_cases hcz : cur ≠ 0
    · simp only [ne_eq, hcz, not_false_eq_true, ↓reduceIte]
      rw [rs_add]
      have h1 : rs (fun b => if ¬((cur : Int) = prev) ∧ b = cur then 1 else 0) 19 ≤ 1 := by
        by_cases hp : (cur : Int) ≠ prev
        · have h19 : 19 = cur + (1 + (19 - cur - 1)) := by omega
          rw [h19, rs_split, rs_split, rs_succ, rs_zero]
          rw [rs_eq_zero (fun i hi => by simp [show i ≠ cur by omega]),
              rs_eq_zero (fun i _ => by simp)]
          simp [ne_eq] at hp; simp [hp]
        · simp [ne_eq] at hp; rw [rs_eq_zero (fun _ _ => by simp [hp])]; omega
      have h2 : rs (fun b => if b = 16 then 1 else 0) 19 = 1 := by decide
      omega
    · simp only [ne_eq, show cur = 0 by omega, not_true_eq_false, ↓reduceIte]
      by_cases hc10 : c1 ≤ 10
      · simp only [hc10, ↓reduceIte]
        have : rs (fun b => if b = 17 then 1 else 0) 19 = 1 := by decide
        omega
      · simp only [hc10, ↓reduceIte]
        have : rs (fun b => if b = 18 then 1 else 0) 19 = 1 := by decide
        omega

theorem rleRun_freq_sum_le {lenFn : Nat → Nat} {maxCode : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    ∀ n ≤ maxCode + 1,
      rs (rleRun lenFn maxCode n).2 19 + (rleRun lenFn maxCode n).1.count ≤ n
  | 0, _ => by unfold rleRun rleInit; simp [rs_eq_zero]
  | n + 1, hn => by
    have ih := rleRun_freq_sum_le hlen n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hcur : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
      exact hlen n (by omega)
    unfold rleRun rleStep; dsimp only
    split
    · dsimp only
      rw [rs_congr (G := (rleRun lenFn maxCode n).2) (fun _ _ => Nat.add_zero _)]
      omega
    · dsimp only [rleNextAfterFlush]
      rw [rs_add]
      have hf := rleFlushFreq_sum_le (prev := (rleRun lenFn maxCode n).1.prevlen)
        (c1 := (rleRun lenFn maxCode n).1.count + 1) hcur hok.2.2.2.2.2.2.1
      omega

theorem rleTotalFreq_sum_le {lenFn : Nat → Nat} {maxCode : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    rs (rleTotalFreq lenFn maxCode) 19 ≤ maxCode + 1 := by
  have h := rleRun_freq_sum_le hlen (maxCode + 1) (Nat.le_refl _)
  unfold rleTotalFreq; omega

theorem rleFlushBits_eq_opt {cur : Nat} {prev : Int} {c1 minCnt : Nat} {blLen : Nat → Nat}
    (hcur : cur ≤ 15) :
    rleFlushBits cur prev c1 minCnt blLen =
      rs (fun b => rleFlushFreq cur prev c1 minCnt b * (blLen b + extraBlbitsNat b)) 19 := by
  have hex_cur : extraBlbitsNat cur = 0 := by
    have hall : (List.range 16).all (fun k => decide (extraBlbitsNat k = 0)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cur (List.mem_range.mpr (by omega)))
  have hex16 : extraBlbitsNat 16 = 2 := by decide
  have hex17 : extraBlbitsNat 17 = 3 := by decide
  have hex18 : extraBlbitsNat 18 = 7 := by decide
  have hsingle : ∀ (k v : Nat), k < 19 →
      rs (fun b => (if b = k then v else 0) * (blLen b + extraBlbitsNat b)) 19 =
        v * (blLen k + extraBlbitsNat k) := by
    intro k v hk
    have h19 : 19 = k + (1 + (19 - k - 1)) := by omega
    rw [h19, rs_split, rs_split, rs_succ, rs_zero]
    rw [rs_eq_zero (fun i hi => by simp [show i ≠ k by omega]),
        rs_eq_zero (fun i _ => by simp)]
    simp
  unfold rleFlushBits rleFlushFreq
  by_cases hc : c1 < minCnt
  · simp only [hc, ↓reduceIte]
    rw [hsingle cur c1 (by omega), hex_cur, Nat.add_zero]
  · simp only [hc, ↓reduceIte]
    by_cases hcz : cur ≠ 0
    · simp only [ne_eq, hcz, not_false_eq_true, ↓reduceIte]
      have hdist : rs (fun b => ((if (cur : Int) ≠ prev ∧ b = cur then 1 else 0) + (if b = 16 then 1 else 0)) *
          (blLen b + extraBlbitsNat b)) 19 =
          rs (fun b => (if (cur : Int) ≠ prev ∧ b = cur then 1 else 0) * (blLen b + extraBlbitsNat b)) 19 +
          rs (fun b => (if b = 16 then 1 else 0) * (blLen b + extraBlbitsNat b)) 19 := by
        rw [← rs_add]; exact rs_congr (fun _ _ => Nat.right_distrib _ _ _)
      rw [hdist, hsingle 16 1 (by decide), hex16]
      by_cases hp : (cur : Int) ≠ prev
      · simp only [ne_eq, hp, not_false_eq_true, true_and, ↓reduceIte]
        rw [hsingle cur 1 (by omega), hex_cur]; omega
      · simp only [hp, false_and, ↓reduceIte]
        rw [rs_eq_zero (fun _ _ => Nat.zero_mul _)]; omega
    · simp only [ne_eq, show cur = 0 by omega, not_true_eq_false, ↓reduceIte]
      by_cases hc10 : c1 ≤ 10
      · simp only [hc10, ↓reduceIte]; rw [hsingle 17 1 (by decide), hex17]; omega
      · simp only [hc10, ↓reduceIte]; rw [hsingle 18 1 (by decide), hex18]; omega

theorem rleBitsRun_eq_opt {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    ∀ n ≤ maxCode + 1,
      rleBitsRun lenFn maxCode blLen n =
        rs (fun b => (rleRun lenFn maxCode n).2 b * (blLen b + extraBlbitsNat b)) 19
  | 0, _ => by unfold rleBitsRun rleRun; simp [rs_eq_zero]
  | n + 1, hn => by
    have ih := rleBitsRun_eq_opt (blLen := blLen) hlen n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hcur : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
      exact hlen n (by omega)
    simp only [rleBitsRun, rleRun, rleStep]
    rw [ih]
    by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
        (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · simp only [ite_eq_left hcont, Nat.add_zero]
    · simp only [ite_eq_right hcont]
      rw [rleFlushBits_eq_opt hcur, ← rs_add]
      exact rs_congr (fun b _ => (Nat.right_distrib _ _ _).symm)

theorem rleTotalBits_eq_opt {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    rleTotalBits lenFn maxCode blLen =
      rs (fun b => rleTotalFreq lenFn maxCode b * (blLen b + extraBlbitsNat b)) 19 :=
  rleBitsRun_eq_opt hlen (maxCode + 1) (Nat.le_refl _)

theorem rleFlushBits_le_7 {cur : Nat} {prev : Int} {c1 minCnt : Nat} {blLen : Nat → Nat}
    (hcur : cur ≤ 15) (hmin3 : 3 ≤ minCnt)
    (hmin4 : cur ≠ 0 → (cur : Int) ≠ prev → 4 ≤ minCnt)
    (hc11 : cur = 0 → ¬ c1 ≤ 10 → 11 ≤ c1)
    (hbl : ∀ b < 19, blLen b ≤ 7) :
    rleFlushBits cur prev c1 minCnt blLen ≤ 7 * c1 := by
  have hb_cur := hbl cur (by omega)
  have hb16 := hbl 16 (by decide)
  have hb17 := hbl 17 (by decide)
  have hb18 := hbl 18 (by decide)
  unfold rleFlushBits
  by_cases hc : c1 < minCnt
  · rw [ite_eq_left hc]
    exact Nat.mul_comm c1 (blLen cur) ▸ Nat.mul_le_mul_right c1 hb_cur
  · rw [ite_eq_right hc]
    by_cases hcz : cur ≠ 0
    · rw [ite_eq_left hcz]
      by_cases hp : (cur : Int) ≠ prev
      · have hm4 := hmin4 hcz hp; rw [ite_eq_left hp]; omega
      · rw [ite_eq_right hp]; omega
    · have hc0 : cur = 0 := Classical.not_not.mp hcz
      rw [ite_eq_right hcz]
      by_cases h10 : c1 ≤ 10
      · rw [ite_eq_left h10]; omega
      · have := hc11 hc0 h10; rw [ite_eq_right h10]; omega

theorem rleBitsRun_le_7 {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hbl : ∀ b < 19, blLen b ≤ 7) :
    ∀ n ≤ maxCode + 1,
      rleBitsRun lenFn maxCode blLen n + 7 * (rleRun lenFn maxCode n).1.count ≤ 7 * n
  | 0, _ => by simp [rleBitsRun, rleRun, rleInit]
  | n + 1, hn => by
    have ih := rleBitsRun_le_7 hlen hbl n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hcur : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
      exact hlen n (by omega)
    simp only [rleBitsRun, rleRun, rleStep]
    by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
        (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · simp only [ite_eq_left hcont]; omega
    · simp only [ite_eq_right hcont, rleNextAfterFlush, Nat.mul_zero, Nat.add_zero]
      have hfb := rleFlushBits_le_7 (cur := (rleRun lenFn maxCode n).1.nextlen)
        (prev := (rleRun lenFn maxCode n).1.prevlen)
        (c1 := (rleRun lenFn maxCode n).1.count + 1)
        (minCnt := (rleRun lenFn maxCode n).1.minCnt)
        hcur hok.2.2.2.2.2.2.1
        (fun hnz hnp => by have := (hok.2.2.2.2.2.2.2.2.2.2.2 ⟨hnz, hnp⟩).2; omega)
        (fun _ h10 => by omega) hbl
      omega

theorem rleTotalBits_le_7 {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hbl : ∀ b < 19, blLen b ≤ 7) :
    rleTotalBits lenFn maxCode blLen ≤ 7 * (maxCode + 1) := by
  have h := rleBitsRun_le_7 hlen hbl (maxCode + 1) (Nat.le_refl _)
  unfold rleTotalBits; omega

private theorem rleRun_lit_code_inv {lenFn : Nat → Nat} {maxCode : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15)
    (hne : ∃ i, i ≤ maxCode ∧ 1 ≤ lenFn i) :
    ∀ n ≤ maxCode + 1,
      (∃ b, 1 ≤ b ∧ b ≤ 15 ∧ 1 ≤ (rleRun lenFn maxCode n).2 b) ∨
      (n ≤ maxCode ∧
        (((rleRun lenFn maxCode n).1.nextlen = 0 ∧ ∀ i ≤ n, lenFn i = 0) ∨
         (1 ≤ (rleRun lenFn maxCode n).1.nextlen ∧ (rleRun lenFn maxCode n).1.nextlen ≤ 15 ∧
          ((rleRun lenFn maxCode n).1.nextlen : Int) ≠ (rleRun lenFn maxCode n).1.prevlen)))
  | 0, _ => by
    right; refine ⟨Nat.zero_le _, ?_⟩
    unfold rleRun rleInit rleExtLen; simp only [Nat.zero_le, ↓reduceIte]
    by_cases hz : lenFn 0 = 0
    · left; exact ⟨hz, fun i hi => by rw [show i = 0 by omega]; exact hz⟩
    · right; have := hlen 0 (Nat.zero_le _); exact ⟨by omega, this, by omega⟩
  | n + 1, hn => by
    rcases rleRun_lit_code_inv hlen hne n (by omega) with ⟨b, hb1, hb15, hpos⟩ | ⟨hn_le, hst⟩
    · left; refine ⟨b, hb1, hb15, ?_⟩
      simp only [rleRun]; omega
    · rcases hst with ⟨hcur0, hall0⟩ | ⟨hcur1, hcur15, hcur_ne⟩
      · by_cases hn_lt : n < maxCode
        · right; refine ⟨by omega, ?_⟩
          have hnxt_eq : rleExtLen lenFn maxCode (n + 1) = lenFn (n + 1) := by
            unfold rleExtLen; simp [show n + 1 ≤ maxCode by omega]
          by_cases hnz1 : lenFn (n + 1) = 0
          · left
            rw [rleRun]; unfold rleStep; dsimp only
            by_cases hc : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
                (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
            · rw [ite_eq_left hc]; simp only [hnxt_eq, hnz1]
              exact ⟨trivial, fun i hi => by by_cases ei : i = n + 1; subst ei; exact hnz1; exact hall0 i (by omega)⟩
            · rw [ite_eq_right hc]; simp only [rleNextAfterFlush, hnxt_eq, hnz1]
              exact ⟨trivial, fun i hi => by by_cases ei : i = n + 1; subst ei; exact hnz1; exact hall0 i (by omega)⟩
          · right
            have hl1 := hlen (n + 1) (by omega)
            have hnc : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
                (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)) := by
              rw [hcur0, hnxt_eq]; intro h; omega
            rw [rleRun]; unfold rleStep; dsimp only
            rw [ite_eq_right hnc]; simp only [rleNextAfterFlush, hnxt_eq, hcur0]
            exact ⟨by omega, hl1, by omega⟩
        · have heq_mc : n = maxCode := by omega
          rcases hne with ⟨i0, hi0, hpos0⟩
          have := hall0 i0 (by omega)
          omega
      · simp only [rleRun, rleStep]
        by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
            (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
        · simp only [ite_eq_left hcont]
          have hn_lt : n < maxCode := by
            apply Classical.byContradiction; intro hge
            have heq_mc : n = maxCode := by omega
            subst heq_mc
            have h65 : rleExtLen lenFn n (n + 1) = 65535 := by unfold rleExtLen; simp [show ¬(n + 1 ≤ n) by omega]
            rw [h65] at hcont; omega
          right; exact ⟨by omega, Or.inr ⟨hcont.2 ▸ hcur1, hcont.2 ▸ hcur15, hcont.2 ▸ hcur_ne⟩⟩
        · simp only [ite_eq_right hcont]
          left
          refine ⟨(rleRun lenFn maxCode n).1.nextlen, hcur1, hcur15, ?_⟩
          unfold rleFlushFreq
          by_cases hc : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.minCnt
          · rw [ite_eq_left hc]; simp; omega
          · rw [ite_eq_right hc, ite_eq_left (by omega : (rleRun lenFn maxCode n).1.nextlen ≠ 0)]
            simp [hcur_ne]; omega

theorem rleTotalFreq_has_lit_code {lenFn : Nat → Nat} {maxCode : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15)
    (hne : ∃ i, i ≤ maxCode ∧ 1 ≤ lenFn i) :
    ∃ b, 1 ≤ b ∧ b ≤ 15 ∧ 1 ≤ rleTotalFreq lenFn maxCode b := by
  rcases rleRun_lit_code_inv hlen hne (maxCode + 1) (Nat.le_refl _) with h | ⟨hc, _⟩
  · exact h
  · omega

/-! ## 2. `scan_tree` Verification (`scanTreeSpec`) -/

def scanTreeRegs (stBid : BlockId) (treeOff maxCode : Nat)
    (r_n r_prev r_cur r_next r_cnt r_maxc r_minc : Val) : RegEnv :=
  [("min_count", r_minc, .int .i32),
   ("max_count", r_maxc, .int .i32),
   ("count", r_cnt, .int .i32),
   ("nextlen", r_next, .int .i32),
   ("curlen", r_cur, .int .i32),
   ("prevlen", r_prev, .int .i32),
   ("n", r_n, .int .i32),
   ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
   ("tree", .ptr stBid (Int64.ofNat treeOff), .ptr ctDataCTy),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

theorem scanTreeRegs_inj {st1 st2 : BlockId} {to1 to2 mc1 mc2 : Nat}
    {hto1 : to1 < 2 ^ 63} {hto2 : to2 < 2 ^ 63}
    {hmc1 : mc1 < 2 ^ 31} {hmc2 : mc2 < 2 ^ 31}
    {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 : Val}
    (heq : scanTreeRegs st1 to1 mc1 a1 b1 c1 d1 e1 f1 g1 =
           scanTreeRegs st2 to2 mc2 a2 b2 c2 d2 e2 f2 g2) :
    st1 = st2 ∧ to1 = to2 ∧ mc1 = mc2 ∧
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 ∧ f1 = f2 ∧ g1 = g2 := by
  unfold scanTreeRegs at heq
  injection heq with hg t1; injection t1 with hf t2; injection t2 with he t3
  injection t3 with hd t4; injection t4 with hc t5; injection t5 with hb t6
  injection t6 with ha t7; injection t7 with hmc t8; injection t8 with htr t9
  injection t9 with hs _
  have eg : g1 = g2 := by injection hg with _ x; injection x with y _
  have ef : f1 = f2 := by injection hf with _ x; injection x with y _
  have ee : e1 = e2 := by injection he with _ x; injection x with y _
  have ed : d1 = d2 := by injection hd with _ x; injection x with y _
  have ec : c1 = c2 := by injection hc with _ x; injection x with y _
  have eb : b1 = b2 := by injection hb with _ x; injection x with y _
  have ea : a1 = a2 := by injection ha with _ x; injection x with y _
  have est : st1 = st2 := by injection hs with _ x; injection x with y _; injection y
  have eto : to1 = to2 := by
    injection htr with _ x; injection x with y _; injection y with _ hoff
    have hti := congrArg Int64.toInt hoff
    rw [TreesBuild.int64_ofNat_toInt to1 hto1, TreesBuild.int64_ofNat_toInt to2 hto2] at hti
    omega
  have emc : mc1 = mc2 := by
    injection hmc with _ x; injection x with y _; injection y with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat hmc1, bv32_ti_ofNat hmc2] at hti
    omega
  exact ⟨est, eto, emc, ea, eb, ec, ed, ee, ef, eg⟩

def ScanTreePre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid : BlockId) (sblk : Block) (treeOff maxCode : Nat)
    (lenFn blFreq0 : Nat → Nat),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    treeOff % 2 = 0 ∧ 1 ≤ maxCode ∧ maxCode ≤ 285 ∧
    treeOff + 4 * (maxCode + 2) ≤ 2748 ∧
    (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    (∃ fc1 dl1 : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1))) (.int .u16) = some (.int .u16 fc1) ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) = some (.int .u16 dl1)) ∧
    (∀ b < 19, blFreq0 b ≤ 600 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b))))

def ScanTreeModByte (treeOff maxCode : Nat) (off : Nat) : Prop :=
  (treeOff + 4 * (maxCode + 1) + 2 ≤ off ∧ off < treeOff + 4 * (maxCode + 1) + 4) ∨
  (2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2)

def ScanTreePost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid : BlockId) (treeOff maxCode : Nat) (lenFn blFreq0 : Nat → Nat),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)] ∧
    treeOff + 4 * (maxCode + 2) ≤ 2748 ∧ maxCode ≤ 285 ∧
    (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    (∀ b < 19, blFreq0 b ≤ 600 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b)))) ∧
    BlkMut m m' stBid (ScanTreeModByte treeOff maxCode) ∧
    Sem.readVal prog.tags m' stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    (∀ b < 19,
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + rleTotalFreq lenFn maxCode b))))

def scanLoopAnn (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (sblk : Block) (treeOff maxCode n : Nat)
      (lenFn blFreq0 : Nat → Nat) (r_cur0 r_cur : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      1 ≤ maxCode ∧ maxCode ≤ 285 ∧ treeOff % 2 = 0 ∧
      treeOff + 4 * (maxCode + 2) ≤ 2748 ∧
      n ≤ maxCode + 1 ∧ meas = maxCode + 1 - n ∧
      let st0 := rleInit (rleExtLen lenFn maxCode 0)
      let (st, df) := rleRun lenFn maxCode n
      s0.regs = scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt)) ∧
      s1.regs = scanTreeRegs stBid treeOff maxCode
        (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen)) r_cur
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt)) ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
      Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
        some (.int .u16 65535#16) ∧
      (∀ b < 19, blFreq0 b ≤ 600 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFreq0 b)))) ∧
      BlkMut s0.mem s1.mem stBid (fun off => 2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2) ∧
      (∀ b < 19,
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + df b))))
  meas := fun s =>
    match s.regs.lookup "max_code", s.regs.lookup "n" with
    | some (.int .i32 bvm, _), some (.int .i32 bvn, _) => bvm.toInt.toNat + 1 - bvn.toInt.toNat
    | _, _ => 0 }

def loopAt1 (l0 : LoopAnn) : Nat → Option LoopAnn
  | 0 => some l0
  | _ + 1 => none

def scanTreeAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := loopAt1 (scanLoopAnn prog) }
    treesTU_fn_scan_tree.body

theorem scanTreeAnn_erase (prog : Prog) :
    (scanTreeAnn prog).erase = treesTU_fn_scan_tree.body :=
  erase_annotateCStmt _ _

def scanTreeStmts (prog : Prog) : List AnnStmt :=
  match scanTreeAnn prog with
  | .block ss => ss
  | _ => []

private theorem bv32_cast_id {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits x)) =
      BitVec.ofInt IntKind.i32.bits x := by
  rw [bv32_valIntNum hlo hhi]

/-- Tail of `scan_tree` loop body after the `if (++count < max_count && ...)` flush branches:
`count = 0; prevlen = curlen; if (nextlen == 0) ...` followed by `n++`. -/
private theorem scanTree_loop_flush_tail
    {prog : Prog} {gEnv : Env} {mS0 m2 : Mem} {os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n : Nat} {lenFn blFreq0 : Nat → Nat} {r_cur0 : Val}
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hbl0_S0 : ∀ b < 19, blFreq0 b ≤ 600 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b))))
    (hcond_f : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
      (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)))
    (hbm_2 : BlkMut mS0 m2 stBid (fun off => 2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2))
    (hbl_2 : ∀ b < 19,
      Sem.readVal prog.tags m2 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + (rleRun lenFn maxCode (n + 1)).2 b))))
    (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop) :
    let st := (rleRun lenFn maxCode n).1
    let cur := st.nextlen
    let nxt := rleExtLen lenFn maxCode (n + 1)
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    let kBody : ContPost := {
      normal := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
      onBreak := fun s' => ob (s'.exitBlock 10 0)
      onContinue := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
      onReturn := oret
      onGoto := fun lbl s' => og lbl (s'.exitBlock 10 0) }
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void kBody
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (st.count + 1)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
        stack := [], mem := m2, os := os }
      (match annStmtAt (scanTreeStmts prog) 9 with
       | .forLoop _ _ _ (.block ss) _ _ => ss.drop 3
       | _ => []) := by
  intro st cur nxt st0 s0 kBody
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hcur_le : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by
    rw [hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hnxt_le : rleExtLen lenFn maxCode (n + 1) ≤ 65535 := by
    unfold rleExtLen
    by_cases hle1 : n + 1 ≤ maxCode
    · rw [ite_eq_left hle1]; have := (hlenS0 (n + 1) hle1).1; omega
    · rw [ite_eq_right hle1]; omega
  dsimp only [kBody, st, cur, nxt, scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux,
    List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop]
  -- `count = 0; prevlen = curlen;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
  dsimp only [scanTreeRegs, RegEnv.set]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq
    (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
    rfl rfl ⟨_, rfl⟩
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl (congrArg (Val.int .i32) (bv32_cast_id (by omega) (by omega)))⟩) ?_
  dsimp only [RegEnv.set]
  -- Helper to close after setting `(maxCnt', minCnt')`
  have hclose : ∀ (maxc' minc' : Nat),
      maxc' = (rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1))).maxCnt →
      minc' = (rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1))).minCnt →
      vcExprDiscard prog zlibPointerConfig contracts gEnv
        ({ regs := scanTreeRegs stBid treeOff maxCode
             (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))
           stack := [], mem := m2, os := os } : SymState) [] []
        (.incDec .postInc (.var "n")) fun s3 _ _ =>
        (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
        (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3 := by
    intro maxc' minc' hmx hmn
    refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only
    have hrs_n : (scanTreeRegs stBid treeOff maxCode (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))).set "n"
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int))) (.int .i32) =
      scanTreeRegs stBid treeOff maxCode
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits minc')) := rfl
    rw [hrs_n]
    have hmeas : (scanLoopAnn prog).meas {
        regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))
        stack := [], mem := m2, os := os } = maxCode + 1 - (n + 1) := by
      change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
        (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = _
      rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]
    have hrle_st : (rleRun lenFn maxCode (n + 1)).1 =
        rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1)) := by
      simp only [rleRun, rleStep, ite_eq_right hcond_f]
    refine ⟨by rw [hmeas]; omega, stBid, sblkS0, treeOff, maxCode, n + 1, lenFn, blFreq0, r_cur0,
      .int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen),
      rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_sz, by omega, hmeas, rfl,
      show scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc')) =
        scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.count))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.minCnt)) by
        rw [hrle_st, hmx, hmn]; rfl,
      hsbS0, hsrwS0, hsszS0, hsbaS0, hlenS0, h65_S0, hbl0_S0, hbm_2, hbl_2⟩
  -- `if (nextlen == 0) { max_count = 138, min_count = 3; } else if (curlen == nextlen) ...`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := rleExtLen lenFn maxCode (n + 1)) (b := 0) (Or.inl rfl) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hnx0 : rleExtLen lenFn maxCode (n + 1) = 0
  · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (138 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only [RegEnv.set]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only [SymState.exitBlock]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hclose 138 3 (by simp [rleNextAfterFlush, hnx0]) (by simp [rleNextAfterFlush, hnx0])
  · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.nextlen) (b := rleExtLen lenFn maxCode (n + 1))
      (Or.inl rfl) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hcn : (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (6 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only [RegEnv.set]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only [SymState.exitBlock]
      simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      exact hclose 6 3 (by simp [rleNextAfterFlush, hnx0, hcn]) (by simp [rleNextAfterFlush, hnx0, hcn])
    · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (7 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only [RegEnv.set]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (4 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only [SymState.exitBlock]
      simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      exact hclose 7 4 (by simp [rleNextAfterFlush, hnx0, hcn]) (by simp [rleNextAfterFlush, hnx0, hcn])

/-- Flush branches (`else if (count < min_count) ...`) of `scan_tree` loop body. -/
private theorem scanTree_loop_flush_vc
    {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblkS0 sblk1 : Block}
    {treeOff maxCode n : Nat} {lenFn blFreq0 : Nat → Nat} {r_cur0 : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hsb1 : m1.blocks stBid = some sblk1) (hsrw1 : sblk1.perm = .rw)
    (hssz1 : 5968 ≤ sblk1.size) (hsba1 : sblk1.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hbl0_S0 : ∀ b < 19, blFreq0 b ≤ 600 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b))))
    (hbm_1 : BlkMut mS0 m1 stBid (fun off => 2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2))
    (hbl_1 : ∀ b < 19,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + (rleRun lenFn maxCode n).2 b))))
    (hcond_f : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
      (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)))
    (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop)
    (og og_if : String → SymState → Prop) :
    let st := (rleRun lenFn maxCode n).1
    let c1 := st.count + 1
    let cur := st.nextlen
    let nxt := rleExtLen lenFn maxCode (n + 1)
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    let kIf : ContPost := {
      normal := fun s1' =>
        vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
          { normal := fun s' =>
              vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
                (.incDec .postInc (.var "n")) fun s3 _ _ =>
                (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
                (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
            onBreak := fun s' => ob (s'.exitBlock 10 0)
            onContinue := fun s' =>
              vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
                (.incDec .postInc (.var "n")) fun s3 _ _ =>
                (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
                (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
            onReturn := oret
            onGoto := fun lbl s' => og lbl (s'.exitBlock 10 0) }
          s1'
          (match annStmtAt (scanTreeStmts prog) 9 with
           | .forLoop _ _ _ (.block ss) _ _ => ss.drop 3
           | _ => [])
      onBreak := fun s' => ob (s'.exitBlock 10 0)
      onContinue := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
      onReturn := oret
      onGoto := og_if }
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void kIf
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
        stack := [], mem := m1, os := os }
      (match annStmtAt (scanTreeStmts prog) 9 with
       | .forLoop _ _ _ (.block ss) _ _ =>
         match annStmtAt ss 2 with
         | .ifStmt _ _ (some elseSt) => elseSt
         | _ => .nop
       | _ => .nop) := by
  intro st c1 cur nxt st0 s0 kIf
  have hst_def : st = (rleRun lenFn maxCode n).1 := rfl
  have hc1_def : c1 = st.count + 1 := rfl
  have hcur_def : cur = st.nextlen := rfl
  have hnxt_def : nxt = rleExtLen lenFn maxCode (n + 1) := rfl
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hsum_le := rleRun_freq_sum_le (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hdf_le : ∀ b < 19, (rleRun lenFn maxCode n).2 b ≤ n := fun b hb =>
    Nat.le_trans (le_rs hb) (by omega)
  have hcur_le : cur ≤ 15 := by
    rw [hcur_def, hst_def, hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hcnt_m : st.count < st.maxCnt := hst_def ▸ hok.2.2.2.2.1
  have hmin3 : 3 ≤ st.minCnt := hst_def ▸ hok.2.2.2.2.2.2.1
  have hmin4 : st.minCnt ≤ 4 := hst_def ▸ hok.2.2.2.2.2.2.2.1
  have hmax138 : st.maxCnt ≤ 138 := hst_def ▸ hok.2.2.2.2.2.2.2.2.1
  have hp1 : -1 ≤ st.prevlen := hst_def ▸ hok.1
  have hp2 : st.prevlen ≤ 15 := hst_def ▸ hok.2.1
  have hrle_df : ∀ b, (rleRun lenFn maxCode (n + 1)).2 b =
      (rleRun lenFn maxCode n).2 b + rleFlushFreq cur st.prevlen c1 st.minCnt b := by
    intro b; simp only [rleRun, rleStep, ite_eq_right hcond_f]; rfl
  have htail := fun (m2 : Mem)
      (hbm2 : BlkMut mS0 m2 stBid (fun off => 2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2))
      (hbl2 : ∀ b < 19, Sem.readVal prog.tags m2 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + (rleRun lenFn maxCode (n + 1)).2 b)))) =>
    scanTree_loop_flush_tail (contracts := contracts) (gEnv := gEnv) (os := os) (r_cur0 := r_cur0)
      hsbS0 hsrwS0 hsszS0 hsbaS0 hmc1 hmc285 hto_al hto_sz hn_le hlenS0 h65_S0 hbl0_S0 hcond_f hbm2 hbl2 ob oret og
  dsimp only [kIf, st0, s0, scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux,
    List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop] at htail ⊢
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcBin_i32_cmp (a := c1) (b := st.minCnt) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
  by_cases hc_min : c1 < st.minCnt
  · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    have hb_old := hdf_le cur (by omega); have hb0 := (hbl0_S0 cur (by omega)).1
    refine vcD_ctData_addEq_u16 (baseOff := 2748) (idx := cur) (foff := 0)
      (oldV := blFreq0 cur + (rleRun lenFn maxCode n).2 cur) (delta := c1) (el := .structTy "ct_data_s")
      h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) (by decide) (by omega) (by omega)
      (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by
        rw [vcExprR_cast_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_
        refine vcCast_int_pure rfl ⟨rfl, rfl, rfl, rfl, .u16, _, rfl, rfl, ?_⟩
        have hv32 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (c1 : Int)) = (c1 : Int) :=
          bv32_valIntNum (by omega) (by omega)
        rw [hv32]
        change valIntNum .u16 (BitVec.ofInt 16 (c1 : Int)) = (c1 : Int)
        rw [bv16_ofInt_natCast]
        exact u16_valIntNum (by omega))
      (by rw [Nat.add_zero]; exact hbl_1 cur (by omega)) ?_
    intro m2 hbm2 hrd2
    dsimp only [SymState.exitBlock]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact htail m2
      ((hbm_1.trans hbm2).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact ⟨by omega, by omega, by omega⟩))
      (fun b hb => by
        rw [hrle_df b]; unfold rleFlushFreq; rw [ite_eq_left hc_min]
        by_cases eb : b = cur
        · subst eb; rw [ite_eq_left rfl, ← Nat.add_assoc]; rw [Nat.add_zero] at hrd2; exact hrd2
        · rw [ite_eq_right eb, Nat.add_zero]
          exact (hbm2.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_1 b hb))
  · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := cur) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hcz : cur ≠ 0
    · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcBin_i32_cmp (a := cur) (b := st.prevlen) (Or.inr (Or.inl rfl)) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
      have h16_old := hdf_le 16 (by decide); have h16_0 := (hbl0_S0 16 (by decide)).1
      have h16_ne : ¬((cur : Int) ≠ st.prevlen ∧ 16 = cur) := by omega
      by_cases hcp : (cur : Int) ≠ st.prevlen
      · rw [cmpOrd_ne_true hcp, show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcStmtGen_expr_mk]
        have hb_old := hdf_le cur (by omega); have hb0 := (hbl0_S0 cur (by omega)).1
        refine vcD_ctData_inc_u16 (baseOff := 2748) (idx := cur) (foff := 0)
          (oldV := blFreq0 cur + (rleRun lenFn maxCode n).2 cur) (el := .structTy "ct_data_s")
          h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) (by decide) (by omega) (by omega)
          (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
          (by rw [Nat.add_zero]; exact hbl_1 cur (by omega)) ?_
        intro mA hbmA hrdA
        dsimp only
        obtain ⟨sblkA, hsbA, hmetaA, _⟩ := hbmA.blkRel sblk1 hsb1
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        refine vcD_ctData_inc_u16 (baseOff := 2748) (idx := 16) (foff := 0)
          (oldV := blFreq0 16 + (rleRun lenFn maxCode n).2 16) (el := .structTy "ct_data_s")
          h.prog_tags_eq rfl hsz_ct hsbA (hmetaA.permEq.symm.trans hsrw1)
          (by rw [hmetaA.baseAddrEq]; omega) (by decide) (by rw [hmetaA.sizeEq]; omega) (by decide)
          (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsbA fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
          (by
            rw [Nat.add_zero]
            exact (hbmA.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
              rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_1 16 (by decide))) ?_
        intro m2 hbm2 hrd2
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact htail m2
          ((hbm_1.trans (hbmA.trans hbm2)).mono (fun _ hi => by
            rcases hi with h0 | (h1 | h2); exact h0; exact ⟨by omega, by omega, by omega⟩; exact ⟨by omega, by omega, by omega⟩))
          (fun b hb => by
            rw [hrle_df b]; unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_left hcz]
            by_cases eb16 : b = 16
            · subst eb16
              rw [ite_eq_right h16_ne, ite_eq_left rfl, Nat.zero_add, ← Nat.add_assoc]
              rw [Nat.add_zero] at hrd2; exact hrd2
            · rw [ite_eq_right eb16, Nat.add_zero]
              by_cases eb : b = cur
              · subst eb
                rw [ite_eq_left ⟨hcp, rfl⟩, ← Nat.add_assoc]
                rw [Nat.add_zero] at hrdA
                exact (hbm2.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsbA (by omega) (by
                  rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans hrdA
              · rw [ite_eq_right (fun h => eb h.2), Nat.add_zero]
                exact ((hbmA.trans hbm2).readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
                  rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; rintro j hj (⟨_, _⟩ | ⟨_, _⟩) <;> omega)).trans (hbl_1 b hb))
      · rw [cmpOrd_ne_false (Classical.not_not.mp hcp), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        refine vcD_ctData_inc_u16 (baseOff := 2748) (idx := 16) (foff := 0)
          (oldV := blFreq0 16 + (rleRun lenFn maxCode n).2 16) (el := .structTy "ct_data_s")
          h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) (by decide) (by omega) (by decide)
          (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
          (by rw [Nat.add_zero]; exact hbl_1 16 (by decide)) ?_
        intro m2 hbm2 hrd2
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact htail m2
          ((hbm_1.trans hbm2).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact ⟨by omega, by omega, by omega⟩))
          (fun b hb => by
            rw [hrle_df b]; unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_left hcz, ite_eq_right (fun h => hcp h.1), Nat.zero_add]
            by_cases eb16 : b = 16
            · subst eb16; rw [ite_eq_left rfl, ← Nat.add_assoc]; rw [Nat.add_zero] at hrd2; exact hrd2
            · rw [ite_eq_right eb16, Nat.add_zero]
              exact (hbm2.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
                rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_1 b hb))
    · rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_cmp (a := c1) (b := 10) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
      by_cases hc10 : c1 ≤ 10
      · rw [cmpOrd_le_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        have h17_old := hdf_le 17 (by decide); have h17_0 := (hbl0_S0 17 (by decide)).1
        refine vcD_ctData_inc_u16 (baseOff := 2748) (idx := 17) (foff := 0)
          (oldV := blFreq0 17 + (rleRun lenFn maxCode n).2 17) (el := .structTy "ct_data_s")
          h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) (by decide) (by omega) (by decide)
          (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
          (by rw [Nat.add_zero]; exact hbl_1 17 (by decide)) ?_
        intro m2 hbm2 hrd2
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact htail m2
          ((hbm_1.trans hbm2).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact ⟨by omega, by omega, by omega⟩))
          (fun b hb => by
            rw [hrle_df b]; unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_left hc10]
            by_cases eb : b = 17
            · subst eb; rw [ite_eq_left rfl, ← Nat.add_assoc]; rw [Nat.add_zero] at hrd2; exact hrd2
            · rw [ite_eq_right eb, Nat.add_zero]
              exact (hbm2.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
                rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_1 b hb))
      · rw [cmpOrd_le_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        have h18_old := hdf_le 18 (by decide); have h18_0 := (hbl0_S0 18 (by decide)).1
        refine vcD_ctData_inc_u16 (baseOff := 2748) (idx := 18) (foff := 0)
          (oldV := blFreq0 18 + (rleRun lenFn maxCode n).2 18) (el := .structTy "ct_data_s")
          h.prog_tags_eq rfl hsz_ct hsb1 hsrw1 (by omega) (by decide) (by omega) (by decide)
          (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
          (vcExprR_arrow_array h.prog_tags_eq rfl hsb1 fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
          (by rw [Nat.add_zero]; exact hbl_1 18 (by decide)) ?_
        intro m2 hbm2 hrd2
        dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact htail m2
          ((hbm_1.trans hbm2).mono (fun _ hi => by rcases hi with h0 | h1; exact h0; exact ⟨by omega, by omega, by omega⟩))
          (fun b hb => by
            rw [hrle_df b]; unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_right hc10]
            by_cases eb : b = 18
            · subst eb; rw [ite_eq_left rfl, ← Nat.add_assoc]; rw [Nat.add_zero] at hrd2; exact hrd2
            · rw [ite_eq_right eb, Nat.add_zero]
              exact (hbm2.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb1 (by omega) (by
                rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl_1 b hb))

/-- Body of `scan_tree` loop for `n ≤ maxCode`. -/
private theorem scanTree_loop_body_vc
    {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n : Nat} {lenFn blFreq0 : Nat → Nat} {r_cur0 r_cur : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hbl0_S0 : ∀ b < 19, blFreq0 b ≤ 600 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b))))
    (hbm_1 : BlkMut mS0 m1 stBid (fun off => 2748 ≤ off ∧ off < 2748 + 4 * 19 ∧ (off - 2748) % 4 < 2))
    (hbl_1 : ∀ b < 19,
      Sem.readVal prog.tags m1 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + (rleRun lenFn maxCode n).2 b)))) :
    let st := (rleRun lenFn maxCode n).1
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    ∀ ob oret og,
      vcStmtGen true prog zlibPointerConfig contracts gEnv .void
        { normal := fun s2 =>
            vcExprDiscard prog zlibPointerConfig contracts gEnv s2 [] []
              (.incDec .postInc (.var "n")) fun s3 _ _ =>
              (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
              (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
          onBreak := ob
          onContinue := fun s2 =>
            vcExprDiscard prog zlibPointerConfig contracts gEnv s2 [] []
              (.incDec .postInc (.var "n")) fun s3 _ _ =>
              (scanLoopAnn prog).meas s3 < maxCode + 1 - n ∧
              (scanLoopAnn prog).inv s0 ((scanLoopAnn prog).meas s3) s3
          onReturn := oret
          onGoto := og }
        { regs := scanTreeRegs stBid treeOff maxCode
            (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen)) r_cur
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.nextlen))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.count))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
          stack := [], mem := m1, os := os }
        (match annStmtAt (scanTreeStmts prog) 9 with
         | .forLoop _ _ _ body _ _ => body
         | _ => .nop) := by
  intro st st0 s0 ob oret og
  have hst_def : st = (rleRun lenFn maxCode n).1 := rfl
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hcur_le : st.nextlen ≤ 15 := by
    rw [hst_def, hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [h.prog_tags_eq, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hbm_1.blkRel sblkS0 hsbS0
  have hsrw1 : sblk1.perm = .rw := hmeta1.permEq.symm.trans hsrwS0
  have hssz1 : 5968 ≤ sblk1.size := by rw [hmeta1.sizeEq]; exact hsszS0
  have hsba1 : sblk1.baseAddr.toNat % 8 = 0 := by rw [hmeta1.baseAddrEq]; exact hsbaS0
  have hn1_rd : Sem.readVal prog.tags m1 stBid (Int64.ofNat (treeOff + 4 * (n + 1) + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (rleExtLen lenFn maxCode (n + 1)))) := by
    have hunch := hbm_1.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16)
      (off := treeOff + 4 * (n + 1) + 2) hsbS0 (by omega)
      (by rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj ⟨_, _, _⟩; omega)
    unfold rleExtLen
    by_cases hle1 : n + 1 ≤ maxCode
    · rw [ite_eq_left hle1]; exact hunch.trans (hlenS0 (n + 1) hle1).2
    · have heq : n + 1 = maxCode + 1 := by omega
      rw [ite_eq_right hle1]
      rw [heq] at hunch ⊢
      exact hunch.trans h65_S0
  have hnxt_le : rleExtLen lenFn maxCode (n + 1) ≤ 65535 := by
    unfold rleExtLen
    by_cases hle1 : n + 1 ≤ maxCode
    · rw [ite_eq_left hle1]; have := (hlenS0 (n + 1) hle1).1; omega
    · rw [ite_eq_right hle1]; omega
  have hcnt_le : st.count ≤ n := hst_def ▸ hok.2.2.2.1
  have hcnt_m : st.count < st.maxCnt := hst_def ▸ hok.2.2.2.2.1
  have hmax138 : st.maxCnt ≤ 138 := hst_def ▸ hok.2.2.2.2.2.2.2.2.1
  have hcur_le_r : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := hcur_le
  have hcnt_le_r : (rleRun lenFn maxCode n).1.count ≤ n := hcnt_le
  have hcnt_m_r : (rleRun lenFn maxCode n).1.count < (rleRun lenFn maxCode n).1.maxCnt := hcnt_m
  have hmax138_r : (rleRun lenFn maxCode n).1.maxCnt ≤ 138 := hmax138
  dsimp only [st, st0, s0, scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux,
    List.any, List.contains, List.elem, Bool.or, annStmtAt]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  simp only [show ∀ a b c d e f g i j k, (scanTreeRegs a b c d e f g i j k).length = 10 from
      fun _ _ _ _ _ _ _ _ _ _ => rfl,
    List.length_nil]
  refine vcD_var_assign_eq
    (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen)) rfl rfl ⟨_, rfl⟩
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, vcCast_int_pure rfl (congrArg (Val.int .i32) (bv32_cast_id (by omega) (by omega)))⟩) ?_
  dsimp only
  rw [show (scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen)) r_cur
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.count))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt))).set "curlen"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen)) (.int .i32) =
    scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.count))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt)) from rfl]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq
    (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1)))) rfl rfl ⟨_, rfl⟩
    (TreesBuild.vcExprR_ctData_read (baseOff := treeOff) (idx := n + 1) (el := ctDataCTy)
      h.prog_tags_eq rfl hsz_ct hsb1 (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by
        rw [vcExprR_binary_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        rw [vcExprR_lit_mk]
        exact vcBin_i32_arith (a := n) (b := 1) (res := ((n + 1 : Nat) : Int)) (Or.inl ⟨rfl, by omega⟩)
          rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) rfl (by omega) (by decide) (by omega)
          ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      hn1_rd
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (by
        simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : rleExtLen lenFn maxCode (n + 1) < 65536)])⟩) ?_
  dsimp only
  rw [show (scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.count))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt))).set "nextlen"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1)))) (.int .i32) =
    scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.count))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt)) from rfl]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var_incDec_i32 (op := .preInc) (a := (rleRun lenFn maxCode n).1.count)
    (a' := (((rleRun lenFn maxCode n).1.count + 1 : Nat) : Int))
    rfl (by dsimp only; omega) (by omega) (by omega) ?_
  dsimp only
  rw [show (scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.count))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt))).set "count"
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (((rleRun lenFn maxCode n).1.count + 1 : Nat) : Int))) (.int .i32) =
    scanTreeRegs stBid treeOff maxCode
      (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (((rleRun lenFn maxCode n).1.count + 1 : Nat) : Int)))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt)) from rfl]
  rw [vcExprR_var_mk]
  change vcVarCont _ _ _ _ _ _ _ _ _ _
    (some (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt), .int .i32))
  rw [vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.count + 1) (b := st.maxCnt)
    (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
  let c1 := st.count + 1
  let cur := st.nextlen
  let nxt := rleExtLen lenFn maxCode (n + 1)
  have hc1_eq : c1 = st.count + 1 := rfl
  have hcur_eq : cur = st.nextlen := rfl
  have hnxt_eq : nxt = rleExtLen lenFn maxCode (n + 1) := rfl
  have hcur_le' : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := hcur_le
  have hnxt_le' : nxt ≤ 65535 := hnxt_le
  have hfl := fun (og_if : String → SymState → Prop) (hcond_f : ¬(c1 < st.maxCnt ∧ cur = nxt)) =>
    scanTree_loop_flush_vc (contracts := contracts) (gEnv := gEnv) (os := os) (r_cur0 := r_cur0)
      h hsbS0 hsrwS0 hsszS0 hsbaS0 hsb1 hsrw1 hssz1 hsba1 hmc1 hmc285 hto_al hto_sz hn_le
      hlenS0 h65_S0 hbl0_S0 hbm_1 hbl_1 hcond_f ob oret og og_if
  dsimp only [scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux,
    List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop] at hfl
  by_cases hc_max : c1 < st.maxCnt
  · have hc_max' : (rleRun lenFn maxCode n).1.count + 1 < st.maxCnt := hc_max
    rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.nextlen) (b := rleExtLen lenFn maxCode (n + 1))
      (Or.inl rfl) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hcn : cur = nxt
    · have hcn' : (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1) := hcn
      rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
      dsimp only [SymState.exitBlock]
      simp only [show ∀ a b c d e f g i j k, (scanTreeRegs a b c d e f g i j k).length = 10 from
          fun _ _ _ _ _ _ _ _ _ _ => rfl,
        List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
        rfl (by dsimp only; omega) (by omega) (by omega) ?_
      dsimp only
      rw [show (scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (((rleRun lenFn maxCode n).1.count + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.minCnt))).set "n"
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int))) (.int .i32) =
        scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt)) from rfl]
      have hcont' : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
          (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1) := ⟨hc_max, hcn'⟩
      have hrle1 : (rleRun lenFn maxCode (n + 1)).1 =
          { (rleRun lenFn maxCode n).1 with nextlen := nxt, count := c1 } := by
        rw [rleRun]; dsimp only; unfold rleStep; dsimp only; rw [ite_eq_left hcont']
      have hbl_next : ∀ b < 19,
          Sem.readVal prog.tags m1 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 (blFreq0 b + (rleRun lenFn maxCode (n + 1)).2 b))) := by
        intro b hb
        have hrle2 : (rleRun lenFn maxCode (n + 1)).2 b = (rleRun lenFn maxCode n).2 b := by
          rw [rleRun]; dsimp only; unfold rleStep; dsimp only; rw [ite_eq_left hcont']; dsimp only; omega
        rw [hrle2]; exact hbl_1 b hb
      refine ⟨(by
          change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
            (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat < maxCode + 1 - n
          rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]; omega),
        stBid, sblkS0, treeOff, maxCode, n + 1, lenFn, blFreq0, r_cur0,
        .int .i32 (BitVec.ofInt IntKind.i32.bits cur),
        rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_sz, by omega,
        (by
          change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
            (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = maxCode + 1 - (n + 1)
          rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]),
        rfl,
        (show scanTreeRegs stBid treeOff maxCode
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt)) =
          scanTreeRegs stBid treeOff maxCode
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.prevlen))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.nextlen))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.count))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.maxCnt))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode (n + 1)).1.minCnt)) by
          rw [hrle1]),
        hsbS0, hsrwS0, hsszS0, hsbaS0, hlenS0, h65_S0, hbl0_S0, hbm_1, hbl_next⟩
    · have hcn' : (rleRun lenFn maxCode n).1.nextlen ≠ rleExtLen lenFn maxCode (n + 1) := hcn
      rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      exact hfl _ (fun h => hcn h.2)
  · have hc_max' : ¬((rleRun lenFn maxCode n).1.count + 1 < st.maxCnt) := hc_max
    rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hfl _ (fun h => hc_max h.1)

theorem scanTree_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_scan_tree (scanTreeAnn prog) (ScanTreePre prog) (ScanTreePost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, sblk, treeOff, maxCode, lenFn, blFreq0,
    rfl, hsb, hsrw, hssz, hsba, hto_al, hmc1, hmc285, hto_sz, hlen0, ⟨fc1, dl1, _, _⟩, hbl0⟩
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [h.prog_tags_eq, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  have hl0_le := (hlen0 0 (by omega)).1
  dsimp only [scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map,
    List.any, List.contains, List.elem, Bool.or]
  simp only [Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  -- 0. `int n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  -- 1. `int prevlen = -1;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  unfold vcUnary vcIntUnOp
  refine ⟨by decide, vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩⟩; subst hr
  -- 2. `int curlen;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  -- 3. `int nextlen = tree[0].Len;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine TreesBuild.vcExprR_ctData_read (baseOff := treeOff) (idx := 0) (el := ctDataCTy)
    h.prog_tags_eq rfl hsz_ct hsb (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
    (hlen0 0 (by omega)).2 ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  have hcast0 : BitVec.ofInt IntKind.i32.bits (valIntNum .u16 (BitVec.ofNat 16 (lenFn 0))) =
      BitVec.ofInt IntKind.i32.bits (lenFn 0) := by
    simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : lenFn 0 < 65536)]
  rw [hcast0]
  -- 4. `int count = 0;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  -- 5. `int max_count = 7;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  -- 6. `int min_count = 4;`
  rw [vcDeclList_nil_mk]; dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only
  have hv_prev : BitVec.ofInt IntKind.i32.bits
      (valIntNum IntKind.i32.promote
        (BitVec.ofInt IntKind.i32.promote.bits (-valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
      BitVec.ofInt IntKind.i32.bits (-1) := by decide
  have hv_0 : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
      BitVec.ofInt IntKind.i32.bits (0 : Nat) := by decide
  have hv_7 : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 7)) =
      BitVec.ofInt IntKind.i32.bits (7 : Nat) := by decide
  have hv_4 : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4)) =
      BitVec.ofInt IntKind.i32.bits (4 : Nat) := by decide
  rw [hv_prev, hv_0, hv_7, hv_4]
  -- Continuation after `if (nextlen == 0) max_count = 138, min_count = 3;`
  let st0 := rleInit (rleExtLen lenFn maxCode 0)
  have hl0_ext : rleExtLen lenFn maxCode 0 = lenFn 0 := by unfold rleExtLen; simp [show 0 ≤ maxCode by omega]
  let kFn : ContPost := {
    normal := fun s' =>
      ScanTreePost prog m os
        [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)]
        .void (s'.exitBlock 3 0).exitFn (s'.exitBlock 3 0).os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' =>
      ScanTreePost prog m os
        [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)]
        rv m' os' }
  have hafter_if0 : ∀ (maxc0 minc0 : Nat),
      maxc0 = st0.maxCnt → minc0 = st0.minCnt →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void kFn
        { regs := scanTreeRegs stBid treeOff maxCode .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn 0)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc0))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits minc0))
          stack := [], mem := m, os := os }
        ((scanTreeStmts prog).drop 8) := by
    intro maxc0 minc0 hmx0 hmn0
    dsimp only [scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux,
      List.any, List.contains, List.elem, Bool.or, List.drop]
    -- 8. `tree[max_code + 1].Len = (ush)0xffff;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_ctData_write_eq (baseOff := treeOff) (idx := maxCode + 1) (foff := 2) (v := 65535#16)
      h.prog_tags_eq rfl hsz_ct hsb hsrw (by omega) hto_al (by omega) (by omega)
      (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by
        rw [vcExprR_binary_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        rw [vcExprR_lit_mk]
        exact vcBin_i32_arith (a := maxCode) (b := 1) (res := ((maxCode + 1 : Nat) : Int))
          (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) rfl
          (by omega) (by decide) (by omega)
          ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      (by
        rw [vcExprR_cast_mk, vcExprR_lit_mk]
        exact vcCast_int_pure rfl ⟨rfl, rfl, rfl, rfl⟩) ?_
    intro mI hbmI hrdI
    dsimp only
    obtain ⟨sblkI, hsbI, hmetaI, _⟩ := hbmI.blkRel sblk hsb
    have hsrwI : sblkI.perm = .rw := hmetaI.permEq.symm.trans hsrw
    have hsszI : 5968 ≤ sblkI.size := by rw [hmetaI.sizeEq]; exact hssz
    have hsbaI : sblkI.baseAddr.toNat % 8 = 0 := by rw [hmetaI.baseAddrEq]; exact hsba
    have hlenI : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
        Sem.readVal prog.tags mI stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenFn i))) :=
      fun i hi => ⟨(hlen0 i hi).1, (hbmI.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hlen0 i hi).2⟩
    have hblI : ∀ b < 19, blFreq0 b ≤ 600 ∧
        Sem.readVal prog.tags mI stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFreq0 b))) :=
      fun b hb => ⟨(hbl0 b hb).1, (hbmI.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsb (by omega) (by
        rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj; omega)).trans (hbl0 b hb).2⟩
    -- 9. `for (n = 0; n <= max_code; n++)`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_forLoop_mk]
    dsimp only [↓reduceIte]
    constructor
    · refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only [scanTreeRegs, RegEnv.set]
      exact ⟨stBid, sblkI, treeOff, maxCode, 0, lenFn, blFreq0, .undef, .undef,
        rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_sz, by omega,
        by change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
             (BitVec.ofInt IntKind.i32.bits (0 : Nat)).toInt.toNat = _
           rw [bv32_toNat_ofInt (by omega)]; rfl,
        by simp [scanTreeRegs, st0, rleInit, hl0_ext, hmx0, hmn0],
        by simp [scanTreeRegs, st0, rleInit, hl0_ext, hmx0, hmn0],
        hsbI, hsrwI, hsszI, hsbaI, hlenI, hrdI, hblI,
        (BlkMut.refl mI stBid).mono (fun _ hc => False.elim hc),
        fun b hb => by dsimp only [rleRun]; rw [Nat.add_zero]; exact (hblI b hb).2⟩
    · intro meas0 sL hinv
      rcases hinv with ⟨stBid', sblk', to', mc', n, lenFn', blFreq0', r_cur0', r_cur',
        hstk1, _, hos1, hmc1', hmc285', hto_al', hto_sz', hn_le, hmeas,
        hr0, hr1, hsb', hsrw', hssz', hsba', hlen', h65', hbl0', hbmL, hblL⟩
      have ⟨est, eto, emc, _, _, _, _, _, _, _⟩ :=
        scanTreeRegs_inj (hto1 := by omega) (hto2 := by omega) (hmc1 := by omega) (hmc2 := by omega) hr0.symm
      subst stBid' to' mc'
      rw [hsbI, Option.some.injEq] at hsb'; subst sblk'
      have hlen_eq : ∀ i ≤ maxCode, lenFn' i = lenFn i := by
        intro i hi
        have heq := (hlen' i hi).2.symm.trans (hlenI i hi).2
        injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by have := (hlen' i hi).1; omega),
            Nat.mod_eq_of_lt (by have := (hlenI i hi).1; omega)] at htn; exact htn
      have hbl0_eq : ∀ b < 19, blFreq0' b = blFreq0 b := by
        intro b hb
        have heq := (hbl0' b hb).2.symm.trans (hblI b hb).2
        injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by have := (hbl0' b hb).1; omega),
            Nat.mod_eq_of_lt (by have := (hblI b hb).1; omega)] at htn; exact htn
      rcases sL with ⟨rL, stkL, mL, osL⟩
      dsimp only at hstk1 hos1 hr1 hbmL hblL
      subst stkL; subst osL; subst rL
      have hokL := rleRun_ok (fun i hi => (hlen' i hi).1) n hn_le
      rw [vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcBin_i32_cmp (a := n) (b := maxCode) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
      by_cases hn_mc : n ≤ maxCode
      · rw [cmpOrd_le_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hbody := scanTree_loop_body_vc (contracts := (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts)
          (gEnv := gEnv) (os := os) (r_cur0 := .undef) (r_cur := r_cur')
          h hsbI hsrwI hsszI hsbaI hmc1 hmc285 hto_al hto_sz hn_mc hlen' h65' hbl0' hbmL hblL
        dsimp only [scanTreeStmts, scanTreeAnn, loopAt1, treesTU_fn_scan_tree, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux,
          List.any, List.contains, List.elem, Bool.or, annStmtAt] at hbody
        have hl0_eq' : rleExtLen lenFn' maxCode 0 = lenFn 0 := by
          unfold rleExtLen; simp [show 0 ≤ maxCode by omega, hlen_eq 0 (by omega)]
        have hst0_eq : rleInit (rleExtLen lenFn' maxCode 0) = st0 := by simp [st0, hl0_ext, hl0_eq']
        rw [hst0_eq] at hbody
        have hs0_eq : scanTreeRegs stBid treeOff maxCode .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn 0)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc0))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits minc0)) =
          scanTreeRegs stBid treeOff maxCode .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt)) := by
          simp [st0, rleInit, hl0_ext, hmx0, hmn0]
        rw [hmeas, hs0_eq]
        exact hbody _ _ _
      · rw [cmpOrd_le_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        have hn_eq : n = maxCode + 1 := by omega
        subst hn_eq
        dsimp only [kFn, SymState.exitBlock, SymState.exitFn]
        simp only [List.take_nil, List.drop_nil, List.map_nil, freeStack_nil]
        have hrle_eq := rleRun_congr hlen_eq (maxCode + 1) (Nat.le_refl _)
        exact ⟨rfl, rfl, stBid, treeOff, maxCode, lenFn, blFreq0, rfl, hto_sz, hmc285, hlen0, hbl0,
          (hbmI.trans hbmL).mono (fun _ hi => by rcases hi with h0 | h1; exact Or.inl h0; exact Or.inr h1),
          (hbmL.readVal_nat_unchanged (tags := prog.tags) (ty := .int .u16) hsbI (by omega) (by
            rw [sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; intro j hj ⟨_, _, _⟩; omega)).trans h65',
          fun b hb => by
            unfold rleTotalFreq
            rw [← hrle_eq.2 b, ← hbl0_eq b hb]
            exact hblL b hb⟩
  -- 7. `if (nextlen == 0) max_count = 138, min_count = 3;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := lenFn 0) (b := 0) (Or.inl rfl) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hl0z : lenFn 0 = 0
  · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (138 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only [RegEnv.set]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    exact hafter_if0 138 3 (by simp [st0, rleInit, hl0_ext, hl0z]) (by simp [st0, rleInit, hl0_ext, hl0z])
  · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hafter_if0 7 4 (by simp [st0, rleInit, hl0_ext, hl0z]) (by simp [st0, rleInit, hl0_ext, hl0z])

noncomputable def scanTreeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_scan_tree (ScanTreePre prog) (ScanTreePost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_scan_tree (scanTreeAnn prog) (ScanTreePre prog) (ScanTreePost prog)
    h.prog_fns_scan_tree (scanTreeAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_scan_tree] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (scanTree_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, sblk, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, rfl, stBid', _, _, _, _, harg, _, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with hst _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect ((hslot.agree stBid hnot).trans hsb),
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m1 m1' m2' os1 os2 args rv hnb hblks
      ⟨rfl, rfl, stBid, treeOff, maxCode, lenFn, blFreq0, rfl, hto_sz, hmc285, hlen0, hbl0, hbm, h65, hbl'⟩
    have hag := hblks stBid
    exact ⟨rfl, rfl, stBid, treeOff, maxCode, lenFn, blFreq0, rfl, hto_sz, hmc285, hlen0, hbl0,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      (readVal_eq_of_blocks_eq prog.tags hag _ _).trans h65,
      fun b hb => (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hbl' b hb)⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, sblk, treeOff, maxCode, lenFn, blFreq0, rfl, hsb, hsrw, hssz, hsba, hto_al, hmc1, hmc285, hto_sz,
       hlen0, ⟨fc1, dl1, hfc1, hdl1⟩, hbl0⟩
    have hs_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    exact ⟨stBid, sblk, treeOff, maxCode, lenFn, blFreq0, rfl, hs_eq.trans hsb, hsrw, hssz, hsba,
      hto_al, hmc1, hmc285, hto_sz,
      fun i hi => ⟨(hlen0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hlen0 i hi).2⟩,
      ⟨fc1, dl1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hfc1,
        (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hdl1⟩,
      fun b hb => ⟨(hbl0 b hb).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hbl0 b hb).2⟩⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, sblk, _, _, _, _, rfl, hsb, _⟩
      ⟨rfl, rfl, stBid', treeOff, maxCode, lenFn, blFreq0, harg, hto_sz, hmc285, hlen0, hbl0, hbm, h65, hbl'⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hst _; subst stBid'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hs_in := hslot.agree stBid hnot
    have hs_drop := dropBlks_blocks_not_mem m_after bs hnot
    exact ⟨rfl, rfl, stBid, treeOff, maxCode, lenFn, blFreq0, harg, hto_sz, hmc285,
      fun i hi => ⟨(hlen0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hlen0 i hi).2⟩,
      fun b hb => ⟨(hbl0 b hb).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hbl0 b hb).2⟩,
      hbm.dropBlks_step hslot hnot,
      (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans h65,
      fun b hb => (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hbl' b hb)⟩

end Zlib.Proof.TreesScan
