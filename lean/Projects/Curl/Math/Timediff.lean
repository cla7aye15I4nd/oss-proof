/-!
# Pure Mathematical Model of `lib/curlx/timediff.c` (`Curl.Math.Timediff`)

Pillar 4 (Stage 2 of refinement): Pure `Int` mathematical specification of
`curlx_mstotv` and `curlx_tvtoms` — ZERO imports of `Core`, `Semantics`, `Logic`, or `Spec`.
Completely immune to C operational semantics changes.
-/

namespace Curl.Math

/-- Pure mathematical model of POSIX `struct timeval`. -/
structure Timeval where
  sec : Int
  usec : Int
  deriving DecidableEq, Repr

/-- Signed 64-bit integer range bounds (`INT64_MIN` .. `INT64_MAX`). -/
def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807

def inI64 (x : Int) : Prop := i64Min ≤ x ∧ x ≤ i64Max

/-- Pure mathematical model of `curlx_mstotv(tv, ms)` on non-null `tv`. -/
def mstotvMath (ms : Int) : Option Timeval :=
  if ms < 0 then none
  else if ms > 0 then some ⟨Int.tdiv ms 1000, Int.tmod ms 1000 * 1000⟩
  else some ⟨0, 0⟩

/-- Pure mathematical model of `curlx_tvtoms(tv)`. -/
def tvtomsMath (tv : Timeval) : Int :=
  tv.sec * 1000 + Int.tdiv tv.usec 1000

/-- Exact overflow-free mathematical domain of `curlx_tvtoms(tv)` under LP64 `int64_t` arithmetic. -/
def tvtomsSafe (tv : Timeval) : Prop :=
  inI64 tv.sec ∧ inI64 tv.usec ∧
  inI64 (tv.sec * 1000) ∧
  inI64 (Int.tdiv tv.usec 1000) ∧
  inI64 (tvtomsMath tv)

/-- `mstotvMath` produces exact non-negative canonical `Timeval` fields in `int64_t` range. -/
theorem mstotvMath_bounds {ms : Int} (hlo : 0 ≤ ms) (hhi : ms ≤ i64Max) :
    ∃ tv, mstotvMath ms = some tv ∧
      0 ≤ tv.sec ∧ tv.sec ≤ 9223372036854775 ∧
      0 ≤ tv.usec ∧ tv.usec ≤ 999000 ∧
      inI64 tv.sec ∧ inI64 tv.usec ∧
      tvtomsSafe tv := by
  unfold mstotvMath
  have hnotLt : ¬(ms < 0) := by omega
  simp only [hnotLt, ↓reduceIte]
  by_cases hgt : ms > 0
  · simp only [hgt, ↓reduceIte]
    have hdiv : Int.tdiv ms 1000 = ms / 1000 := Int.tdiv_eq_ediv_of_nonneg hlo
    have hmod : Int.tmod ms 1000 = ms % 1000 := Int.tmod_eq_emod_of_nonneg hlo
    have hsecLo : 0 ≤ Int.tdiv ms 1000 := by rw [hdiv]; omega
    have hsecHi : Int.tdiv ms 1000 ≤ 9223372036854775 := by rw [hdiv]; unfold i64Max at hhi; omega
    have husecLo : 0 ≤ Int.tmod ms 1000 * 1000 := by rw [hmod]; omega
    have husecHi : Int.tmod ms 1000 * 1000 ≤ 999000 := by rw [hmod]; omega
    have hback : Int.tdiv (Int.tmod ms 1000 * 1000) 1000 = ms % 1000 := by
      rw [Int.tdiv_eq_ediv_of_nonneg husecLo, hmod]
      omega
    have hsum : Int.tdiv ms 1000 * 1000 + Int.tdiv (Int.tmod ms 1000 * 1000) 1000 = ms := by
      rw [hdiv, hback]; omega
    refine ⟨⟨Int.tdiv ms 1000, Int.tmod ms 1000 * 1000⟩, rfl, hsecLo, hsecHi, husecLo, husecHi, ?_⟩
    simp only [inI64, tvtomsSafe, tvtomsMath, i64Min, i64Max] at hhi ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by rw [hback]; omega, by rw [hback]; omega⟩,
      ⟨by rw [hsum]; omega, by rw [hsum]; omega⟩⟩
  · simp only [hgt, ↓reduceIte]
    refine ⟨⟨0, 0⟩, rfl, by decide, by decide, by decide, by decide, ?_⟩
    simp only [inI64, tvtomsSafe, tvtomsMath, i64Min, i64Max]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩⟩

/-- Exact pure-math round-trip theorem: `tvtomsMath (mstotvMath ms) = ms` for all `ms ≥ 0`. -/
theorem tvtomsMath_mstotvMath_roundtrip {ms : Int} {tv : Timeval}
    (hlo : 0 ≤ ms) (h : mstotvMath ms = some tv) :
    tvtomsMath tv = ms := by
  unfold mstotvMath at h
  have hnotLt : ¬(ms < 0) := by omega
  simp only [hnotLt, ↓reduceIte] at h
  by_cases hgt : ms > 0
  · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
    subst h
    dsimp only [tvtomsMath]
    have hdiv : Int.tdiv ms 1000 = ms / 1000 := Int.tdiv_eq_ediv_of_nonneg hlo
    have hmod : Int.tmod ms 1000 = ms % 1000 := Int.tmod_eq_emod_of_nonneg hlo
    have husecLo : 0 ≤ Int.tmod ms 1000 * 1000 := by rw [hmod]; omega
    rw [Int.tdiv_eq_ediv_of_nonneg husecLo, hdiv, hmod]
    omega
  · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
    subst h
    have h0 : ms = 0 := by omega
    subst h0
    rfl

end Curl.Math
