import Logic.Interface.WPRules

/-!
# Proof-Producing, Semantic-Agnostic Pure-Math VCGen (`Logic.Interface.VCGen`)

Pillar 3: Generates purely mathematical verification conditions (`List Prop`) using
ONLY the opaque rules of `Logic.Interface.WPRules` — ZERO imports of `Semantics/`,
ZERO MetaM symbolic execution over operational small-step continuations.
-/

namespace Logic.Interface.VCGen

open Core Logic.Interface

/-- Pure mathematical VC generator on Core-IR statements for return-safety goals.
Returns `some vcs` when all statements are structurally handled, emitting ONLY
pure mathematical side-conditions (e.g., `IntKind.inRange` bounds). -/
def genPureVCs (retTy : CTy) : Stmt → Option (List Prop)
  | .skip => some []
  | .seq s1 s2 => do
    let v1 ← genPureVCs retTy s1
    let v2 ← genPureVCs retTy s2
    return v1 ++ v2
  | .returnStmt (some (.intLit k v)) =>
    if retTy == .int k then some [k.inRange v = true] else none
  | _ => none

/-- Pure mathematical soundness of `genPureVCs` strictly against the opaque `CProgramLogic`
interface (NEVER touches `Semantics/`!). -/
theorem genPureVCs_sound (L : CProgramLogic) (prog : Program) (fn : SymRef) (retTy : CTy)
    (s : Stmt) (vcs : List Prop)
    (hgen : genPureVCs retTy s = some vcs)
    (hall : ∀ p ∈ vcs, p) :
    ∀ env, IProp.entails
      (@IProp.emp L.Heap L.sepAlg)
      (L.wp prog fn retTy s (fun _ => @IProp.emp L.Heap L.sepAlg)
        (fun _ => @IProp.emp L.Heap L.sepAlg) env) := by
  induction s generalizing vcs with
  | skip =>
    intro env
    exact L.wp_skip prog fn retTy (fun _ => @IProp.emp L.Heap L.sepAlg)
      (fun _ => @IProp.emp L.Heap L.sepAlg) env
  | seq s1 s2 ih1 ih2 =>
    simp only [genPureVCs, bind, Option.bind, pure, Pure.pure] at hgen
    cases h1 : genPureVCs retTy s1 with
    | none => simp [h1] at hgen
    | some v1 =>
      simp [h1] at hgen
      cases h2 : genPureVCs retTy s2 with
      | none => simp [h2] at hgen
      | some v2 =>
        simp [h2] at hgen
        subst hgen
        intro env
        have hp1 := ih1 v1 h1 (fun p hp => hall p (List.mem_append_left v2 hp))
        have hp2 := ih2 v2 h2 (fun p hp => hall p (List.mem_append_right v1 hp))
        refine IProp.entails_trans (hp1 env) ?_
        refine IProp.entails_trans ?_ (L.wp_seq prog fn retTy s1 s2 _ _ env)
        exact L.wp_conseq prog fn retTy s1 _ _ _ _ env hp2 (fun _ => IProp.entails_refl _)
  | returnStmt val? =>
    cases val? with
    | none => simp [genPureVCs] at hgen
    | some e =>
      cases e with
      | intLit k v =>
        simp only [genPureVCs] at hgen
        split at hgen
        · rename_i hty
          have hret : retTy = .int k := eq_of_beq hty
          subst hret
          cases hgen
          intro env
          exact L.wp_return_int prog fn k v (fun _ => @IProp.emp L.Heap L.sepAlg)
            (fun _ => @IProp.emp L.Heap L.sepAlg) env (hall _ (List.mem_singleton_self _))
        · cases hgen
      | _ => simp [genPureVCs] at hgen
  | _ => simp [genPureVCs] at hgen

end Logic.Interface.VCGen
