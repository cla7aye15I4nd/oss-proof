/-!
# Pure Mathematical Model for `DemoCli` (`DemoCli.Math`)

Pillar 4 (Stage 2): 100% pure mathematics.
Enforced by `check-arch`: this module MUST NOT import `Core`, `Semantics`, `Logic`, or `Spec`.
Even if the underlying C semantics or memory model are rewritten completely,
this file requires ZERO changes and ZERO recompilation.
-/

namespace DemoCli.Math

/-- Pure specification of clamping an integer into `[0, 10]`. -/
def clampMath (n : Int) : Int :=
  if n < 0 then 0 else if n > 10 then 10 else n

theorem clampMath_bounds (n : Int) : 0 ≤ clampMath n ∧ clampMath n ≤ 10 := by
  unfold clampMath
  split
  · omega
  · split <;> omega

/-- Pure functional state of the accumulation loop (`acc = ∑_{k=0}^{i-1} k`). -/
structure LoopState where
  limit : Int
  i : Int
  acc : Int

def LoopState.inv (s : LoopState) : Prop :=
  0 ≤ s.limit ∧ s.limit ≤ 10 ∧
  0 ≤ s.i ∧ s.i ≤ s.limit ∧
  0 ≤ s.acc ∧ s.acc ≤ s.i * 10

def LoopState.init (limit : Int) : LoopState :=
  { limit := limit, i := 0, acc := 0 }

def LoopState.step (s : LoopState) : LoopState :=
  { limit := s.limit, i := s.i + 1, acc := s.acc + s.i }

theorem LoopState.inv_init {limit : Int} (hlo : 0 ≤ limit) (hhi : limit ≤ 10) :
    (LoopState.init limit).inv := by
  simp [LoopState.inv, LoopState.init]
  omega

theorem LoopState.inv_step {s : LoopState} (hinv : s.inv) (hlt : s.i < s.limit) :
    (LoopState.step s).inv := by
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [LoopState.inv, LoopState.step]
  refine ⟨h1, h2, by omega, by omega, by omega, ?_⟩
  omega

theorem LoopState.inv_exit_bounds {s : LoopState} (hinv : s.inv) :
    0 ≤ s.acc ∧ s.acc ≤ 100 := by
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6⟩
  omega

theorem LoopState.inv_step_no_overflow {s : LoopState} (hinv : s.inv) (hlt : s.i < s.limit) :
    0 ≤ s.acc + s.i ∧ s.acc + s.i ≤ 110 ∧ 0 ≤ s.i + 1 ∧ s.i + 1 ≤ 10 := by
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6⟩
  omega

end DemoCli.Math
