import Logic.WP.Stmt

/-!
# From Iris's adequacy theorem to `Semantics.Safe` (`Logic.Adequacy`)

The trusted statement is about `Semantics.step`; Iris's adequacy theorem is about the thread pool
of a `Language`. This file connects the two for the language instance of `Logic.Lang`:

* `reach_of_star` — every run of `Semantics.step` is a run of the one-thread pool;
* `safe_of_adequate` — Iris's `adequate .NotStuck` gives `Semantics.Safe`, and the postcondition
  on every returned state;
* `c_adequacy` — `wp_strong_adequacy_gen` with the heaplet camera: a heaplet that holds in the initial
  state is handed to the proof as fragment ownership.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Iris.ProgramLogic.Language Iris.ProgramLogic.Language.Notation

local stepindex Nat

/-- The ghost functors a closed proof needs: Iris's invariants and later credits, and the heaplet
camera. -/
noncomputable def cFunctors : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨HeapF⟩
  | _ => ⟨constOF Unit⟩

instance instInvGpreS_cFunctors : InvGpreS cFunctors where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3

instance instElemG_cFunctors : ElemG cFunctors HeapF := by exists 4

variable {prog : Program} {ext : ExtFn}

theorem toRun_ub {e : CExpr prog ext} {σ : CState prog} (h : (toRun e σ).isUB = true) : e = .ub := by
  cases e <;> simp [toRun, RunState.isUB] at h ⊢

theorem toRun_returned {e : CExpr prog ext} {σ : CState prog} {rv : Val} {m : Mem} {os : OSState}
    (h : toRun e σ = .returned rv m os) : e = .ret rv ∧ σ.m = m ∧ σ.os = os := by
  cases e <;> simp [toRun] at h ⊢
  exact h

/-- Every run of `Semantics.step` is a run of the one-thread Iris pool. -/
theorem reach_of_star {e0 : CExpr prog ext} {σ0 : CState prog} {s' : RunState}
    (h : Star (Step prog ext) (toRun e0 σ0) s') :
    ∃ (e : CExpr prog ext) (σ : CState prog), ([e0], σ0) -·->ₜₚ* ([e], σ) ∧ toRun e σ = s' := by
  generalize hs : toRun e0 σ0 = s at h
  induction h with
  | refl => exact ⟨e0, σ0, .refl, hs⟩
  | tail _ hyz ih =>
    obtain ⟨e, σ, hreach, heq⟩ := ih
    obtain ⟨o, ho⟩ := hyz
    cases e with
    | run s fs =>
      subst heq
      let p : CExpr prog ext × CState prog := ofRun σ (step prog ext o (.running s fs σ.g σ.m σ.os))
      refine ⟨p.1, p.2, hreach.tail ⟨[], ?_⟩, ?_⟩
      · exact Language.Step.of_primStep (t₁ := []) (t₂ := [])
          (primStep_iff.mpr ⟨rfl, rfl, s, fs, o, rfl, rfl⟩)
      · rw [← ho]; exact toRun_ofRun σ _
    | ret v => subst heq; exact ⟨.ret v, σ, hreach, ho⟩
    | exit c => subst heq; exact ⟨.exit c, σ, hreach, ho⟩
    | ub => subst heq; exact ⟨.ub, σ, hreach, ho⟩

/-- Iris adequacy, read back on the repository semantics. -/
theorem safe_of_adequate {e0 : CExpr prog ext} {σ0 : CState prog} {φ : CVal → CState prog → Prop}
    (had : adequate .NotStuck e0 σ0 φ) :
    Safe prog ext (toRun e0 σ0) ∧
    ∀ rv m' os', Star (Step prog ext) (toRun e0 σ0) (.returned rv m' os') →
      ∃ g', φ (.ret rv) ⟨g', m', os'⟩ := by
  constructor
  · intro s' hstar hub
    obtain ⟨e, σ, hreach, rfl⟩ := reach_of_star hstar
    cases toRun_ub hub
    exact ub_not_notStuck σ (had.adequate_not_stuck [.ub] σ .ub rfl hreach (by simp))
  · intro rv m' os' hstar
    obtain ⟨e, σ, hreach, heq⟩ := reach_of_star hstar
    obtain ⟨rfl, rfl, rfl⟩ := toRun_returned heq
    exact ⟨σ.g, had.adequate_result [] σ (.ret rv) hreach⟩

section adequacy

variable {GF : BundledGFunctors}

private theorem both_valid (H : Heaplet) : ✓ ((● (PcmR.ok H) : HeapR) • ◯ (PcmR.ok H)) :=
  Auth.auth_both_valid_discrete.mpr
    ⟨ORA.inc_refl _, (PcmR.valid_def _).mpr (by simp [PcmR.IsValid, PcmR.ok])⟩

/-- **Adequacy for the C language instance, with the final memory.** A heaplet `H0` that holds
in the initial state is handed to the proof as fragment ownership, together with the token of the
frame the thread starts in. The postcondition is an assertion over heaplets: on every returned or
exited state it holds of a fragment of a heaplet that holds in that state, so a fact about the
final memory follows from it. -/
theorem c_adequacy [InvGpreS GF] [ElemG GF HeapF] (e : CExpr prog ext) (σ : CState prog)
    (P : CVal → Heaplet → Prop) (H0 hRo : Heaplet)
    (hcRo : Heaplet.compat H0 hRo)
    (hH : Heaplet.Holds σ.g σ.m (Heaplet.op H0 hRo))
    (hRoHeld : RoGlobalsHeld prog hRo)
    (hns : NoSig σ.os) (hd : 0 < σ.m.stackDepth)
    (hstat : Eval.StaticInitOk prog σ.m)
    (Hwp : ∀ [CGS HasLC.hasLC GF], CGS.errnoBlk (GF := GF) = σ.os.errnoBlk →
      iprop(ownFrag (GF := GF) H0 ∗ frameTok) ⊢ WP e {{ v, lift (P v) }}) :
    adequate .NotStuck e σ (fun v σ' => ∃ h F, Opened σ.os.errnoBlk σ' h F ∧ P v h) := by
  refine (adequate_alt _ e σ _).mpr ?_
  intro t2 σ2 hreach
  obtain ⟨n, κs, hsteps⟩ := (Language.erasedStep_nSteps _ _).mp hreach
  apply wp_strong_adequacy_gen (GF := GF) (hlc := HasLC.hasLC) .NotStuck (Hsteps := hsteps)
    (numLaters := fun _ => 0)
  intro inst
  imod iOwn_alloc (F := HeapF) (GF := GF) _ (both_valid H0) with ⟨%γ, Hown⟩
  imod iOwn_alloc (F := HeapF) (GF := GF) _ (both_valid (Heaplet.ofStackFuel 1)) with ⟨%γf, Hd⟩
  letI : CGS HasLC.hasLC GF := ⟨γ, γf, σ.os.errnoBlk⟩
  icases iOwn_op.mp $$ Hown with ⟨Ha, Hf⟩
  icases iOwn_op.mp $$ Hd with ⟨Hd, Ht⟩
  imodintro
  iexists (fun σ _ _ _ => stInterp σ), [(fun v => lift (P v))], (fun _ => iprop(True)),
    (fun _ _ _ _ => fupd_intro)
  dsimp only
  isplitl [Ha Hd]
  · unfold stInterp ownAuth authAt
    iexists H0, Heaplet.ofStackFuel 1, hRo; iframe; ipureintro
    exact ⟨hcRo, hH, hRoHeld, hns, hd, hstat, rfl⟩
  isplitl [Hf Ht]
  · iapply BigSepL2.bigSepL2_singleton.mpr
    iapply Hwp rfl
    unfold ownFrag frameTok fragAt
    iframe
  iintro %es' %t2' %Heq %_ %HNS Hst Hwptp _
  icases BigSepL2.bigSepL2_cons_inv_right $$ Hwptp with ⟨%e', %_, %Heq', Hpost, H⟩
  subst Heq' Heq
  icases BigSepL2.bigSepL2_nil_inv_right $$ H with %Heq
  subst Heq
  cases h : ToVal.toVal e' with
  | none =>
    iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
    ipureintro
    refine ⟨fun v2 t2'' heq => ?_, fun e2 _ => HNS e2 rfl⟩
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    rw [heq.1, ToVal.toVal_coe] at h
    cases h
  | some v =>
    simp only [Option.elim_some]
    unfold lift
    icases Hpost with ⟨%hh, %hP, Hf⟩
    icases stInterp_open σ2 hh $$ [$Hst $Hf] with ⟨%F, %hop, -⟩
    iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
    ipureintro
    refine ⟨fun v2 t2'' heq => ?_, fun e2 _ => HNS e2 rfl⟩
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    rw [heq.1, ToVal.toVal_coe] at h
    cases h
    exact ⟨hh, F, hop, hP⟩

end adequacy

end Logic
