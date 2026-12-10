import Logic.Auto
import Logic.Contract
import DemoCli.Code
import DemoCli.Math

/-!
# `DemoCli` on the Iris-based logic (`DemoCli.IrisProof`)

The same theorem as `DemoCli.Final.safety`, proved with the rules of `Logic/WP` and the symbolic
executor of `Logic.Auto`:

* `clamp_holds` — `clamp_count` returns `clampMath n`;
* `main_holds` — `main` against its contract, with 63 frames of stack: the call of
  `clamp_count` by its specification, the loop by Löb induction with the invariant of
  `DemoCli.Math.LoopState`;
* `safety` — `Spec.ContractSafety` for the linked program, by `Logic.contractSafety_of_proved`.

The first-order proof (`DemoCli.Proof`, `DemoCli.FinalTheorem`) stays beside it.
-/

namespace DemoCli.IrisProof

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Logic.Interface.VCGen (evalCast_i32_inv)
open DemoCli.Code DemoCli.Math

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF] {ext : ExtFn}

local bi (IProp GF)

/-- The linked program. -/
abbrev prog : Program := linkTUs tus
/-- `static int clamp_count(int n)`. -/
abbrev clampFn : FnDef := demoTU.fns[0]!
/-- `int main(int argc, char **argv)`. -/
abbrev mainFn : FnDef := demoTU.fns[1]!

/-- `clamp_count(n)` returns `clampMath n`. -/
def clampSpec : FnSpec GF where
  pre args := iprop(⌜∃ n : Int, args = [.int .i32 n] ∧ -2147483648 ≤ n ∧ n ≤ 2147483647⌝)
  post args rv := iprop(⌜∃ n : Int, args = [.int .i32 n] ∧ rv = .int .i32 (clampMath n)⌝)

theorem clamp_holds : ⊢ fnHolds (GF := GF) prog ext clampFn clampSpec := by
  wp_start
  iintro %hpre
  obtain ⟨n, rfl, hlo, hhi⟩ := hpre
  wp_run
  all_goals (isplitr; iapply stackRes_nil; ipureintro; exact ⟨n, rfl, by simp [clampMath, *]⟩)

/-- What `main` returns. -/
def mainPost : List AbsVal → AbsVal → Heaplet → Prop :=
  fun _ rv _ => ∃ r : Int, rv = .int .i32 r ∧ 0 ≤ r ∧ r ≤ 100

/-- The loop invariant of `main`: the locals hold a state of the mathematical model. -/
def loopInv (limit : Int) (env : AbsEnv) : Prop :=
  ∃ s : LoopState, s.inv ∧ s.limit = limit ∧ env.vals "limit" = some (.int .i32 s.limit) ∧
    env.vals "i" = some (.int .i32 s.i) ∧ env.vals "acc" = some (.int .i32 s.acc)

theorem main_holds :
    ⊢ fnHolds (GF := GF) prog ext mainFn (entrySpec prog mainContract 63 mainPost) := by
  wp_start
  obtain ⟨a0, a1, rfl, hcast0, hcast1⟩ := argsOk_two hargs rfl rfl
  obtain ⟨argc, rfl, hlo, hhi⟩ := evalCast_i32_inv hcast0
  have hcl := clampMath_bounds argc
  iintro ⟨Hfuel, Hglob, -⟩
  ihave ⟨Hf1, -⟩ := (stackFuel_split 1 62).mp $$ Hfuel
  wp_run
  -- `__t1 = clamp_count(argc)`
  wp_call clampFn clamp_holds
  isplitl [Hf1]
  · iexact Hf1
  iintro !>
  isplitr
  · ipureintro; exact ⟨argc, rfl, hlo, hhi⟩
  iintro %rv %hrv
  obtain ⟨n, hn, rfl⟩ := hrv
  cases hn
  wp_bind
  iintro -
  wp_run
  -- `while (i < limit) { acc = acc + i; i = i + 1; }`
  iapply (wpA_loeb (fun env =>
    iprop(⌜loopInv (clampMath argc) env⌝ ∗ lift (c99InitialGlobals prog)))) $$ [] [Hglob]
  · iintro !> %env ⟨%hI, Hglob⟩ IH
    obtain ⟨s, ⟨h1, h2, h3, h4, h5, h6⟩, hlim, hl, hi, hacc⟩ := hI
    wp_step
    wp_step
    · wp_run
      iapply IH
      isplitr
      · ipureintro
        exact ⟨⟨s.limit, s.i + 1, s.acc + s.i⟩,
          LoopState.inv_step ⟨h1, h2, h3, h4, h5, h6⟩ (by omega),
          hlim, by simp [AbsEnv.update, hl], by simp [AbsEnv.update], by simp [AbsEnv.update]⟩
      · iexact Hglob
    · -- `return acc`
      wp_run
      isplitr
      · iapply stackRes_nil
      · iapply (lift_mono _) $$ Hglob
        intro _ _; exact ⟨s.acc, rfl, by omega, by omega⟩
  · isplitr
    · ipureintro
      exact ⟨LoopState.init (clampMath argc), LoopState.inv_init hcl.1 hcl.2, rfl,
        by simp [LoopState.init, AbsEnv.update], by simp [LoopState.init, AbsEnv.update],
        by simp [LoopState.init, AbsEnv.update]⟩
    · iexact Hglob

end

/-- **`DemoCli.Final.safety`, on the Iris-based logic**: the same statement over
`Semantics.step`, for every external model. -/
theorem safety (ext : ExtFn) : Spec.ContractSafety tus contracts ext :=
  contractSafety_of_proved tus contracts ext (fuel := 63) fun c hc => by
    obtain rfl : c = mainContract := by simpa [contracts] using hc
    refine ⟨mainFn, mainPost, rfl, rfl, rfl, rfl, fun args rv h hR => ?_, main_holds⟩
    obtain ⟨r, rfl, h0, h100⟩ := hR
    refine ensuresOf_pure ⟨?_, ?_⟩ <;>
      simp [c99SpecPred, Interface.PureEval.evalPureSpec, Interface.PureEval.evalSpecInt?,
        Interface.PureEval.asInt?, *]

end DemoCli.IrisProof
