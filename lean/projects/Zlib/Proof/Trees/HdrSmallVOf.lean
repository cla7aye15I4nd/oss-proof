import Zlib.Proof.Trees.HdrSmallFinal
import Zlib.Proof.Math.HdrSmallLP

/-!
# Relaxation quantities of a dynamic block (`Zlib.Proof.TreesHdrSmallVOf`)

`vOf` assembles the `HdrSmall.LPV` quantities of one block: leaf counts and weights per length
and region (`A` literals, `B` length codes, `D` distance codes, `e` end-of-block), RLE symbol
counts of both trees (zero symbols split at the end-of-block code), zero-run counts, block size.
-/

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal

/-- **Named fact (not yet exported).** If a dummy (weightless leaf) exists, all lengths are `≤ 1`. -/
def DummyShape (freq len : Nat → Nat) (N : Nat) : Prop :=
  (∃ i < N, freq i = 0 ∧ len i ≠ 0) → ∀ j < N, len j ≤ 1

/-- **Named fact (not yet exported).** The distance tree has a leaf. -/
def DistNonempty (len : Nat → Nat) : Prop := ∃ i < 30, len i ≠ 0

/-- Number of `i ∈ [lo, hi)` with `len i = l`. -/
def cntIn (len : Nat → Nat) (lo hi l : Nat) : Nat :=
  rs (fun i => if lo ≤ i ∧ len i = l then 1 else 0) hi

/-- Total weight of the `i ∈ [lo, hi)` with `len i = l`. -/
def wtIn (F len : Nat → Nat) (lo hi l : Nat) : Nat :=
  rs (fun i => if lo ≤ i ∧ len i = l then F i else 0) hi

/-- Number of weightless (dummy) leaves `i ∈ [lo, hi)` of length `l`. -/
def dumIn (F len : Nat → Nat) (lo hi l : Nat) : Nat :=
  rs (fun i => if lo ≤ i ∧ len i = l ∧ F i = 0 then 1 else 0) hi

/-- Number of maximal zero runs of `len` starting in `[lo, hi)` (a run starts at `i` if
`len i = 0` and `i = lo` or `len (i - 1) ≠ 0`). -/
def runsIn (len : Nat → Nat) (lo hi : Nat) : Nat :=
  rs (fun i => if lo ≤ i ∧ len i = 0 ∧ (i = lo ∨ len (i - 1) ≠ 0) then 1 else 0) hi

/-- Maximum of `f` on `[0, N)`. -/
def mx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (mx f k) (f k)

theorem le_mx (f : Nat → Nat) : ∀ N, ∀ i < N, f i ≤ mx f N
  | 0, _, h => absurd h (by omega)
  | N + 1, i, h => by
    unfold mx
    by_cases hi : i = N
    · subst hi; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_mx f N i (by omega)) (Nat.le_max_left _ _)

theorem mx_attained (f : Nat → Nat) : ∀ N, 0 < N → ∃ i < N, f i = mx f N
  | 0, h => absurd h (by omega)
  | N + 1, _ => by
    unfold mx
    by_cases hN : N = 0
    · subst hN; exact ⟨0, by omega, by simp [mx]⟩
    · obtain ⟨i, hi, hfi⟩ := mx_attained f N (by omega)
      by_cases hle : mx f N ≤ f N
      · exact ⟨N, by omega, (Nat.max_eq_right hle).symm⟩
      · exact ⟨i, by omega, by rw [Nat.max_eq_left (by omega)]; exact hfi⟩

/-- RLE symbol counts of the literal/length array flushed before position `256` (region `A`). -/
@[irreducible] def rleA (len : Nat → Nat) (maxL s : Nat) : Nat := (rleRun len maxL 256).2 s

/-- The relaxation quantities of a block. -/
def vOf (pblk : Machine.Block) (litBuf n maxL maxD hdr : Nat) (lLen dLen : Nat → Nat) : LPV where
  hA := cntIn lLen 0 256
  hB := fun l => if l = 0 then 0 else cntIn lLen 257 286 l
  hD := cntIn dLen 0 30
  e := fun l => if lLen 256 = l then 1 else 0
  wA := wtIn (symLtreeFreq pblk litBuf n) lLen 0 256
  wB := wtIn (symLtreeFreq pblk litBuf n) lLen 257 286
  wD := wtIn (symDtreeFreq pblk litBuf n) dLen 0 30
  dd := dumIn (symDtreeFreq pblk litBuf n) dLen 0 30
  da := dumIn (symLtreeFreq pblk litBuf n) lLen 0 256
  qL := fun l => if 1 ≤ l ∧ l ≤ 15 then rleTotalFreq lLen maxL l else 0
  qD := fun l => if l ≤ 15 then rleTotalFreq dLen maxD l else 0
  qL16 := rleTotalFreq lLen maxL 16
  qD16 := rleTotalFreq dLen maxD 16
  z0A := rleA lLen maxL 0
  z17A := rleA lLen maxL 17
  z18A := rleA lLen maxL 18
  z0B := rleTotalFreq lLen maxL 0 - rleA lLen maxL 0
  z17B := rleTotalFreq lLen maxL 17 - rleA lLen maxL 17
  z18B := rleTotalFreq lLen maxL 18 - rleA lLen maxL 18
  z0D := rleTotalFreq dLen maxD 0
  z17D := rleTotalFreq dLen maxD 17
  z18D := rleTotalFreq dLen maxD 18
  RA := min (S11 (cntIn lLen 0 256) + 1) (256 - S11 (cntIn lLen 0 256))
  RB := min (S11 (fun l => if l = 0 then 0 else cntIn lLen 257 286 l) + 1)
    (29 - S11 (fun l => if l = 0 then 0 else cntIn lLen 257 286 l))
  RD := min (S11 (cntIn dLen 0 30) + 1) (30 - S11 (cntIn dLen 0 30))
  Lc := rs (symLtreeFreq pblk litBuf n) 256
  M := rs (symDtreeFreq pblk litBuf n) 30
  n := n
  lb := litBuf
  H := hdr

section VOfProj
variable (pblk : Machine.Block) (litBuf n maxL maxD hdr : Nat) (lLen dLen : Nat → Nat)
theorem vOf_hA : (vOf pblk litBuf n maxL maxD hdr lLen dLen).hA = cntIn lLen 0 256 := rfl
theorem vOf_hB : (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB = fun l => if l = 0 then 0 else cntIn lLen 257 286 l := rfl
theorem vOf_hD : (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD = cntIn dLen 0 30 := rfl
theorem vOf_e : (vOf pblk litBuf n maxL maxD hdr lLen dLen).e = fun l => if lLen 256 = l then 1 else 0 := rfl
theorem vOf_wA : (vOf pblk litBuf n maxL maxD hdr lLen dLen).wA = wtIn (symLtreeFreq pblk litBuf n) lLen 0 256 := rfl
theorem vOf_wB : (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB = wtIn (symLtreeFreq pblk litBuf n) lLen 257 286 := rfl
theorem vOf_wD : (vOf pblk litBuf n maxL maxD hdr lLen dLen).wD = wtIn (symDtreeFreq pblk litBuf n) dLen 0 30 := rfl
theorem vOf_dd : (vOf pblk litBuf n maxL maxD hdr lLen dLen).dd = dumIn (symDtreeFreq pblk litBuf n) dLen 0 30 := rfl
theorem vOf_da : (vOf pblk litBuf n maxL maxD hdr lLen dLen).da = dumIn (symLtreeFreq pblk litBuf n) lLen 0 256 := rfl
theorem vOf_qL : (vOf pblk litBuf n maxL maxD hdr lLen dLen).qL = fun l => if 1 ≤ l ∧ l ≤ 15 then rleTotalFreq lLen maxL l else 0 := rfl
theorem vOf_qD : (vOf pblk litBuf n maxL maxD hdr lLen dLen).qD = fun l => if l ≤ 15 then rleTotalFreq dLen maxD l else 0 := rfl
theorem vOf_qL16 : (vOf pblk litBuf n maxL maxD hdr lLen dLen).qL16 = rleTotalFreq lLen maxL 16 := rfl
theorem vOf_qD16 : (vOf pblk litBuf n maxL maxD hdr lLen dLen).qD16 = rleTotalFreq dLen maxD 16 := rfl
theorem vOf_z0A : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z0A = rleA lLen maxL 0 := rfl
theorem vOf_z17A : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z17A = rleA lLen maxL 17 := rfl
theorem vOf_z18A : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z18A = rleA lLen maxL 18 := rfl
theorem vOf_z0B : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z0B = rleTotalFreq lLen maxL 0 - rleA lLen maxL 0 := rfl
theorem vOf_z17B : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z17B = rleTotalFreq lLen maxL 17 - rleA lLen maxL 17 := rfl
theorem vOf_z18B : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z18B = rleTotalFreq lLen maxL 18 - rleA lLen maxL 18 := rfl
theorem vOf_z0D : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z0D = rleTotalFreq dLen maxD 0 := rfl
theorem vOf_z17D : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z17D = rleTotalFreq dLen maxD 17 := rfl
theorem vOf_z18D : (vOf pblk litBuf n maxL maxD hdr lLen dLen).z18D = rleTotalFreq dLen maxD 18 := rfl
theorem vOf_RA : (vOf pblk litBuf n maxL maxD hdr lLen dLen).RA = min (S11 (cntIn lLen 0 256) + 1) (256 - S11 (cntIn lLen 0 256)) := rfl
theorem vOf_RB : (vOf pblk litBuf n maxL maxD hdr lLen dLen).RB = min (S11 (fun l => if l = 0 then 0 else cntIn lLen 257 286 l) + 1)
    (29 - S11 (fun l => if l = 0 then 0 else cntIn lLen 257 286 l)) := rfl
theorem vOf_RD : (vOf pblk litBuf n maxL maxD hdr lLen dLen).RD = min (S11 (cntIn dLen 0 30) + 1) (30 - S11 (cntIn dLen 0 30)) := rfl
theorem vOf_Lc : (vOf pblk litBuf n maxL maxD hdr lLen dLen).Lc = rs (symLtreeFreq pblk litBuf n) 256 := rfl
theorem vOf_M : (vOf pblk litBuf n maxL maxD hdr lLen dLen).M = rs (symDtreeFreq pblk litBuf n) 30 := rfl
theorem vOf_n : (vOf pblk litBuf n maxL maxD hdr lLen dLen).n = n := rfl
theorem vOf_lb : (vOf pblk litBuf n maxL maxD hdr lLen dLen).lb = litBuf := rfl
theorem vOf_H : (vOf pblk litBuf n maxL maxD hdr lLen dLen).H = hdr := rfl
end VOfProj

/-- In the range, all lengths are `≤ 11` (`FibDepth`, weight `≤ 251 + 2 < fib 14`). -/
theorem len_le_11 {freq len : Nat → Nat} {N : Nat} (h : FibDepth freq len N)
    (hW : rs freq N ≤ 251) : ∀ i < N, len i ≤ 11 :=
  len_le_11_of_fibDepth h (by omega)

end Zlib.Proof.HdrSmall
